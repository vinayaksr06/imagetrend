const canvas = document.getElementById("canvas");
const ctx = canvas.getContext("2d");

const fitSelect = document.getElementById("fitSelect");
const cropFocusWrap = document.getElementById("cropFocusWrap");
const cropFocusInput = document.getElementById("cropFocus");
const modeSelect = document.getElementById("modeSelect");
const touchSelect = document.getElementById("touchSelect");
const pixelSizeSelect = document.getElementById("pixelSizeSelect");
const gridToggleBtn = document.getElementById("gridToggleBtn");
const replayBtn = document.getElementById("replayBtn");
const imageInput = document.getElementById("imageInput");
const fullscreenBtn = document.getElementById("fullscreenBtn");
const hideHudBtn = document.getElementById("hideHudBtn");
const showHudBtn = document.getElementById("showHudBtn");
const hudEl = document.getElementById("hud");
const statusEl = document.getElementById("status");

// Native 16:9 Full HD buffer keeps pixels razor-sharp on fullscreen displays
const CANVAS_W = 1920;
const CANVAS_H = 1080;
const DEFAULT_IMAGES = ["myphoto.jpeg", "myphoto.jpg"];

const GRID_PRESETS = {
    3: { cols: 640, rows: 360, gap: 1 },
    4: { cols: 480, rows: 270, gap: 1 },
    5: { cols: 384, rows: 216, gap: 1 },
    8: { cols: 240, rows: 135, gap: 1 },
    12: { cols: 160, rows: 90, gap: 2 }
};

const isLittleEndian = (() => {
    const u32 = new Uint32Array([0x0a0b0c0d]);
    const u8 = new Uint8Array(u32.buffer);
    return u8[0] === 0x0d;
})();

function packRGBA(r, g, b, a = 255) {
    return isLittleEndian
        ? ((a << 24) | (b << 16) | (g << 8) | r) >>> 0
        : ((r << 24) | (g << 16) | (b << 8) | a) >>> 0;
}

const BG_U32 = packRGBA(5, 5, 5, 255);

canvas.width = CANVAS_W;
canvas.height = CANVAS_H;

const frameImageData = ctx.createImageData(CANVAS_W, CANVAS_H);
const frameBuf = new Uint32Array(frameImageData.data.buffer);
const settledBuf = new Uint32Array(CANVAS_W * CANVAS_H);

let currentImage = null;
let showGrid = true;
let cols = 480;
let rows = 270;
let cellSize = 4;
let drawSize = 3;
let gap = 1;
let totalCells = 0;

// Structure-of-arrays pixel storage for zero-GC 60fps animation
let pActive = new Uint8Array(0);
let pSettled = new Uint8Array(0);
let pDisturbed = new Uint8Array(0);
let pR = new Uint8Array(0);
let pG = new Uint8Array(0);
let pB = new Uint8Array(0);
let pTx = new Int16Array(0);
let pTy = new Int16Array(0);
let pX = new Float32Array(0);
let pY = new Float32Array(0);
let pVx = new Float32Array(0);
let pVy = new Float32Array(0);
let pSx = new Float32Array(0);
let pSy = new Float32Array(0);
let pDelay = new Float32Array(0);
let pDuration = new Float32Array(0);
let pDistNorm = new Float32Array(0);
let pColDelay = new Float32Array(0);
let pRowNorm = new Float32Array(0);
let pColorU32 = new Uint32Array(0);
let pTrailU32 = new Uint32Array(0);
let pShadowU32 = new Uint32Array(0);

// Wave/refraction accumulation buffers (avoids black tears under moved pixels)
let cellTouched = new Uint8Array(0);
let waveDx = new Float32Array(0);
let waveDy = new Float32Array(0);
let waveLightR = new Float32Array(0);
let waveLightG = new Float32Array(0);
let waveLightB = new Float32Array(0);
let touchedCells = new Int32Array(0);
let touchedCount = 0;

let activeList = new Int32Array(0);
let activeCount = 0;
let disturbedList = new Int32Array(0);
let disturbedCount = 0;

let animationId = null;
let hoverAnimId = null;
let runId = 0;
let isAssembled = false;

const activePointers = new Map();
const ripples = [];
const swirls = [];
const MAX_RIPPLES = 14;
let lastSpawn = { x: -9999, y: -9999, t: 0 };

function showStatus(message, isError = false) {
    statusEl.textContent = message;
    statusEl.className = isError ? "status error" : "status";
    statusEl.hidden = false;
}

function hideStatus() {
    statusEl.hidden = true;
}

function clamp(val, min, max) {
    return val < min ? min : val > max ? max : val;
}

function easeInOutCubic(t) {
    return t < 0.5 ? 4 * t * t * t : 1 - Math.pow(-2 * t + 2, 3) / 2;
}

function easeOutBack(t) {
    const c1 = 1.70158;
    const c3 = c1 + 1;
    return 1 + c3 * Math.pow(t - 1, 3) + c1 * Math.pow(t - 1, 2);
}

function stopAnimations() {
    if (animationId !== null) {
        cancelAnimationFrame(animationId);
        animationId = null;
    }
    if (hoverAnimId !== null) {
        cancelAnimationFrame(hoverAnimId);
        hoverAnimId = null;
    }
    activePointers.clear();
    ripples.length = 0;
    swirls.length = 0;
    disturbedCount = 0;
    touchedCount = 0;
    if (cellTouched.length) {
        cellTouched.fill(0);
        waveDx.fill(0);
        waveDy.fill(0);
        waveLightR.fill(0);
        waveLightG.fill(0);
        waveLightB.fill(0);
    }
}

function stampRect(buf, rx, ry, size, colorU32) {
    const x0 = rx | 0;
    const y0 = ry | 0;
    const s = size | 0;
    if (s <= 0 || x0 >= CANVAS_W || y0 >= CANVAS_H || x0 + s <= 0 || y0 + s <= 0) return;

    const startX = x0 < 0 ? 0 : x0;
    const startY = y0 < 0 ? 0 : y0;
    const endX = x0 + s > CANVAS_W ? CANVAS_W : x0 + s;
    const endY = y0 + s > CANVAS_H ? CANVAS_H : y0 + s;

    for (let y = startY; y < endY; y++) {
        let idx = y * CANVAS_W + startX;
        for (let x = startX; x < endX; x++) {
            buf[idx++] = colorU32;
        }
    }
}

function drawImageCover(targetCtx, img, targetW, targetH, focusY = 0.35) {
    const imgAspect = img.width / img.height;
    const targetAspect = targetW / targetH;
    let sx = 0;
    let sy = 0;
    let sw = img.width;
    let sh = img.height;

    if (imgAspect > targetAspect) {
        sw = img.height * targetAspect;
        sx = (img.width - sw) * 0.5;
    } else {
        sh = img.width / targetAspect;
        sy = (img.height - sh) * focusY;
    }

    targetCtx.drawImage(img, sx, sy, sw, sh, 0, 0, targetW, targetH);
}

function drawImageContain(targetCtx, img, targetW, targetH) {
    const imgAspect = img.width / img.height;
    const targetAspect = targetW / targetH;
    let dw = targetW;
    let dh = targetH;
    let dx = 0;
    let dy = 0;

    if (imgAspect > targetAspect) {
        dh = Math.round(targetW / imgAspect);
        dy = Math.floor((targetH - dh) / 2);
    } else {
        dw = Math.round(targetH * imgAspect);
        dx = Math.floor((targetW - dw) / 2);
    }

    targetCtx.drawImage(img, 0, 0, img.width, img.height, dx, dy, dw, dh);
    return { dx, dy, dw, dh };
}

function syncFocusVisibility() {
    cropFocusWrap.hidden = fitSelect.value !== "cover";
}

function allocateGridArrays(n) {
    if (pActive.length === n) return;
    pActive = new Uint8Array(n);
    pSettled = new Uint8Array(n);
    pDisturbed = new Uint8Array(n);
    pR = new Uint8Array(n);
    pG = new Uint8Array(n);
    pB = new Uint8Array(n);
    pTx = new Int16Array(n);
    pTy = new Int16Array(n);
    pX = new Float32Array(n);
    pY = new Float32Array(n);
    pVx = new Float32Array(n);
    pVy = new Float32Array(n);
    pSx = new Float32Array(n);
    pSy = new Float32Array(n);
    pDelay = new Float32Array(n);
    pDuration = new Float32Array(n);
    pDistNorm = new Float32Array(n);
    pColDelay = new Float32Array(n);
    pRowNorm = new Float32Array(n);
    pColorU32 = new Uint32Array(n);
    pTrailU32 = new Uint32Array(n);
    pShadowU32 = new Uint32Array(n);

    cellTouched = new Uint8Array(n);
    waveDx = new Float32Array(n);
    waveDy = new Float32Array(n);
    waveLightR = new Float32Array(n);
    waveLightG = new Float32Array(n);
    waveLightB = new Float32Array(n);
    touchedCells = new Int32Array(n);

    activeList = new Int32Array(n);
    disturbedList = new Int32Array(n);
}

function buildPortrait(skipIntro = false) {
    if (!currentImage) return;

    stopAnimations();
    runId += 1;
    isAssembled = false;

    cellSize = parseInt(pixelSizeSelect.value, 10) || 4;
    const preset = GRID_PRESETS[cellSize] || GRID_PRESETS[4];
    cols = preset.cols;
    rows = preset.rows;
    gap = showGrid ? preset.gap : 0;
    drawSize = cellSize - gap;
    totalCells = cols * rows;

    const temp = document.createElement("canvas");
    temp.width = cols;
    temp.height = rows;

    const tctx = temp.getContext("2d");
    tctx.imageSmoothingEnabled = true;
    tctx.imageSmoothingQuality = "high";
    tctx.fillStyle = "#050505";
    tctx.fillRect(0, 0, cols, rows);

    const fitMode = fitSelect.value;
    let containBounds = null;

    if (fitMode === "cover") {
        const focusY = (parseInt(cropFocusInput.value, 10) || 0) / 100;
        drawImageCover(tctx, currentImage, cols, rows, focusY);
    } else if (fitMode === "ambient") {
        const blurCanvas = document.createElement("canvas");
        blurCanvas.width = 24;
        blurCanvas.height = 14;
        const bctx = blurCanvas.getContext("2d");
        bctx.imageSmoothingEnabled = true;
        bctx.imageSmoothingQuality = "high";
        drawImageCover(bctx, currentImage, 24, 14, 0.35);

        tctx.drawImage(blurCanvas, 0, 0, 24, 14, 0, 0, cols, rows);
        tctx.fillStyle = "rgba(5, 5, 5, 0.38)";
        tctx.fillRect(0, 0, cols, rows);

        drawImageContain(tctx, currentImage, cols, rows);
    } else {
        containBounds = drawImageContain(tctx, currentImage, cols, rows);
    }

    let data;
    try {
        data = tctx.getImageData(0, 0, cols, rows).data;
    } catch (err) {
        if (err && err.name === "SecurityError") {
            showStatus(
                'Browser blocked reading the image over file://. Open with a local server (e.g. Live Server) or click "Load Photo".',
                true
            );
            return;
        }
        throw err;
    }

    hideStatus();
    allocateGridArrays(totalCells);

    const centerCol = (cols - 1) / 2;
    const centerRow = (rows - 1) / 2;
    const maxDist = Math.hypot(centerCol, centerRow) || 1;
    const colPhase = new Float32Array(cols);
    for (let x = 0; x < cols; x++) colPhase[x] = Math.random() * 550;

    for (let y = 0; y < rows; y++) {
        const rowNorm = y / rows;
        const dyCenter = y - centerRow;
        const ty = y * cellSize;

        for (let x = 0; x < cols; x++) {
            const idx = y * cols + x;

            if (
                containBounds &&
                (x < containBounds.dx ||
                    x >= containBounds.dx + containBounds.dw ||
                    y < containBounds.dy ||
                    y >= containBounds.dy + containBounds.dh)
            ) {
                pActive[idx] = 0;
                continue;
            }

            const di = idx * 4;
            const a = data[di + 3];
            if (a < 15) {
                pActive[idx] = 0;
                continue;
            }

            const alpha = a / 255;
            const r = Math.round(data[di] * alpha + 5 * (1 - alpha));
            const g = Math.round(data[di + 1] * alpha + 5 * (1 - alpha));
            const b = Math.round(data[di + 2] * alpha + 5 * (1 - alpha));

            const tr = Math.round(r * 0.35 + 5 * 0.65);
            const tg = Math.round(g * 0.35 + 5 * 0.65);
            const tb = Math.round(b * 0.35 + 5 * 0.65);

            const sr = Math.round(r * 0.42);
            const sg = Math.round(g * 0.42);
            const sb = Math.round(b * 0.42);

            pActive[idx] = 1;
            pSettled[idx] = 0;
            pDisturbed[idx] = 0;
            pR[idx] = r;
            pG[idx] = g;
            pB[idx] = b;
            pTx[idx] = x * cellSize;
            pTy[idx] = ty;
            pX[idx] = x * cellSize;
            pY[idx] = ty;
            pVx[idx] = 0;
            pVy[idx] = 0;
            pDistNorm[idx] = Math.hypot(x - centerCol, dyCenter) / maxDist;
            pColDelay[idx] = colPhase[x];
            pRowNorm[idx] = rowNorm;
            pColorU32[idx] = packRGBA(r, g, b, 255);
            pTrailU32[idx] = packRGBA(tr, tg, tb, 255);
            pShadowU32[idx] = packRGBA(sr, sg, sb, 255);
        }
    }

    if (skipIntro) {
        drawSettledImmediate();
    } else {
        startAnimation();
    }
}

function drawSettledImmediate() {
    settledBuf.fill(BG_U32);

    for (let idx = 0; idx < totalCells; idx++) {
        if (!pActive[idx]) continue;
        pX[idx] = pTx[idx];
        pY[idx] = pTy[idx];
        pSettled[idx] = 1;
        stampRect(settledBuf, pTx[idx], pTy[idx], drawSize, pColorU32[idx]);
    }

    frameBuf.set(settledBuf);
    ctx.putImageData(frameImageData, 0, 0);
    isAssembled = true;
}

function startAnimation() {
    if (!totalCells) return;

    stopAnimations();
    const myRunId = ++runId;
    const mode = modeSelect.value;
    isAssembled = false;
    activeCount = 0;

    settledBuf.fill(BG_U32);
    frameBuf.fill(BG_U32);
    ctx.putImageData(frameImageData, 0, 0);

    const maxSx = Math.max(1, CANVAS_W - drawSize);
    const maxSy = Math.max(1, CANVAS_H - drawSize);

    for (let idx = 0; idx < totalCells; idx++) {
        if (!pActive[idx]) continue;

        pSettled[idx] = 0;
        pDisturbed[idx] = 0;
        pVx[idx] = 0;
        pVy[idx] = 0;

        if (mode === "assemble") {
            const sx = Math.random() * maxSx;
            const sy = Math.random() * maxSy;
            pSx[idx] = sx;
            pSy[idx] = sy;
            pX[idx] = sx;
            pY[idx] = sy;
            pDelay[idx] = pDistNorm[idx] * 460 + Math.random() * 150;
            pDuration[idx] = 900 + Math.random() * 300;
        } else if (mode === "rain") {
            const sx = pTx[idx];
            const sy = -drawSize - Math.random() * (CANVAS_H * 0.35);
            pSx[idx] = sx;
            pSy[idx] = sy;
            pX[idx] = sx;
            pY[idx] = sy;
            pDelay[idx] = pColDelay[idx] + (1 - pRowNorm[idx]) * 900;
            pDuration[idx] = 520 + pRowNorm[idx] * 420;
        } else {
            pSx[idx] = pTx[idx];
            pSy[idx] = pTy[idx];
            pX[idx] = pTx[idx];
            pY[idx] = pTy[idx];
            pDelay[idx] = pDistNorm[idx] * 950 + Math.random() * 130;
            pDuration[idx] = 440;
        }

        activeList[activeCount++] = idx;
    }

    if (activeCount === 0) return;

    const startTime = performance.now();

    function frame(now) {
        if (myRunId !== runId) return;

        const elapsed = now - startTime;
        let writeIdx = 0;

        for (let k = 0; k < activeCount; k++) {
            const idx = activeList[k];
            const elapsedP = elapsed - pDelay[idx];
            if (elapsedP >= pDuration[idx]) {
                pX[idx] = pTx[idx];
                pY[idx] = pTy[idx];
                pSettled[idx] = 1;
                stampRect(settledBuf, pTx[idx], pTy[idx], drawSize, pColorU32[idx]);
            } else {
                activeList[writeIdx++] = idx;
            }
        }
        activeCount = writeIdx;

        frameBuf.set(settledBuf);

        for (let k = 0; k < activeCount; k++) {
            const idx = activeList[k];
            const elapsedP = elapsed - pDelay[idx];

            if (elapsedP < 0) {
                if (mode === "assemble") {
                    stampRect(frameBuf, pSx[idx], pSy[idx], drawSize, pColorU32[idx]);
                }
                continue;
            }

            const rawT = elapsedP / pDuration[idx];

            if (mode === "assemble") {
                const eased = easeInOutCubic(rawT);
                const x = pSx[idx] + (pTx[idx] - pSx[idx]) * eased;
                const y = pSy[idx] + (pTy[idx] - pSy[idx]) * eased;
                pX[idx] = x;
                pY[idx] = y;
                stampRect(frameBuf, x, y, drawSize, pColorU32[idx]);
            } else if (mode === "rain") {
                const eased = rawT * rawT;
                const y = pSy[idx] + (pTy[idx] - pSy[idx]) * eased;
                pY[idx] = y;
                if (y + drawSize < 0) continue;

                const tx = pTx[idx];
                stampRect(frameBuf, tx, y - cellSize * 2, drawSize, pTrailU32[idx]);
                stampRect(frameBuf, tx, y - cellSize, drawSize, pTrailU32[idx]);
                stampRect(frameBuf, tx, y, drawSize, pColorU32[idx]);
            } else {
                const scale = Math.max(0, easeOutBack(rawT));
                const size = Math.max(1, Math.round(drawSize * scale));
                const off = Math.floor((drawSize - size) / 2);
                stampRect(frameBuf, pTx[idx] + off, pTy[idx] + off, size, pColorU32[idx]);
            }
        }

        ctx.putImageData(frameImageData, 0, 0);

        if (activeCount > 0) {
            animationId = requestAnimationFrame(frame);
        } else {
            animationId = null;
            isAssembled = true;
        }
    }

    animationId = requestAnimationFrame(frame);
}

function getCanvasCoords(e) {
    const rect = canvas.getBoundingClientRect();
    const w = rect.width || 1;
    const h = rect.height || 1;
    return {
        x: (e.clientX - rect.left) * (CANVAS_W / w),
        y: (e.clientY - rect.top) * (CANVAS_H / h)
    };
}

function markTouched(idx) {
    if (!cellTouched[idx]) {
        cellTouched[idx] = 1;
        touchedCells[touchedCount++] = idx;
    }
}

function markDisturbed(idx) {
    if (!pDisturbed[idx]) {
        pDisturbed[idx] = 1;
        disturbedList[disturbedCount++] = idx;
    }
}

function spawnRipple(x, y, type, isStrong) {
    if (ripples.length >= MAX_RIPPLES) {
        ripples.shift();
    }
    ripples.push({
        type,
        x,
        y,
        radius: 2,
        maxRadius: isStrong ? 340 : 190,
        speed: isStrong ? 9.5 : 7.5,
        wavelength: type === "glow" ? 64 : 44,
        amplitude: isStrong ? 1.0 : 0.55
    });
}

function stepRipples() {
    const halfDraw = drawSize * 0.5;
    for (let w = ripples.length - 1; w >= 0; w--) {
        const wave = ripples[w];
        wave.radius += wave.speed;

        if (wave.radius >= wave.maxRadius) {
            ripples.splice(w, 1);
            continue;
        }

        const innerR = Math.max(0, wave.radius - wave.wavelength * 1.5);
        const outerR = Math.min(wave.maxRadius, wave.radius + wave.wavelength * 1.3);
        const innerSq = innerR * innerR;
        const outerSq = outerR * outerR;
        const progress = wave.radius / wave.maxRadius;
        const fade = (1 - progress) * (1 - progress);

        const minCol = Math.max(0, Math.floor((wave.x - outerR) / cellSize));
        const maxCol = Math.min(cols - 1, Math.ceil((wave.x + outerR) / cellSize));
        const minRow = Math.max(0, Math.floor((wave.y - outerR) / cellSize));
        const maxRow = Math.min(rows - 1, Math.ceil((wave.y + outerR) / cellSize));

        const sigma = wave.wavelength * (wave.type === "glow" ? 0.55 : 0.85);
        const invSigmaSq = 1 / (sigma * sigma);

        for (let r = minRow; r <= maxRow; r++) {
            for (let c = minCol; c <= maxCol; c++) {
                const idx = r * cols + c;
                if (!pActive[idx]) continue;

                const dx = pTx[idx] + halfDraw - wave.x;
                const dy = pTy[idx] + halfDraw - wave.y;
                const distSq = dx * dx + dy * dy;
                if (distSq < innerSq || distSq > outerSq) continue;

                const dist = Math.sqrt(distSq) || 0.001;
                const delta = dist - wave.radius;
                const envelope = Math.exp(-(delta * delta) * invSigmaSq) * fade * wave.amplitude;

                if (wave.type === "glow") {
                    const nx = dx / dist;
                    const ny = dy / dist;
                    waveDx[idx] += nx * envelope * 1.4;
                    waveDy[idx] += ny * envelope * 1.4;
                    waveLightR[idx] += envelope * 42;
                    waveLightG[idx] += envelope * 78;
                    waveLightB[idx] += envelope * 56;
                } else {
                    const phase = (delta / wave.wavelength) * Math.PI * 2;
                    const slope = Math.cos(phase) * envelope;
                    const nx = dx / dist;
                    const ny = dy / dist;
                    const dirLight = (nx * 0.65 + ny * 0.65) * slope * 38;
                    waveDx[idx] += nx * slope * 3.8;
                    waveDy[idx] += ny * slope * 3.8;
                    waveLightR[idx] += dirLight;
                    waveLightG[idx] += dirLight;
                    waveLightB[idx] += dirLight;
                }

                markTouched(idx);
            }
        }
    }
}

function stepSwirls(now) {
    const halfDraw = drawSize * 0.5;
    for (let s = swirls.length - 1; s >= 0; s--) {
        const sw = swirls[s];

        if (sw.active) {
            if (!sw.isPress && now - sw.lastMove > 140) {
                sw.active = false;
                sw.targetAngle = 0;
            } else {
                sw.angle += (sw.targetAngle - sw.angle) * 0.16;
            }
        } else {
            sw.angle *= 0.88;
        }

        if (!sw.active && Math.abs(sw.angle) < 0.015) {
            swirls.splice(s, 1);
            continue;
        }

        const radiusSq = sw.radius * sw.radius;
        const minCol = Math.max(0, Math.floor((sw.x - sw.radius) / cellSize));
        const maxCol = Math.min(cols - 1, Math.ceil((sw.x + sw.radius) / cellSize));
        const minRow = Math.max(0, Math.floor((sw.y - sw.radius) / cellSize));
        const maxRow = Math.min(rows - 1, Math.ceil((sw.y + sw.radius) / cellSize));

        for (let r = minRow; r <= maxRow; r++) {
            for (let c = minCol; c <= maxCol; c++) {
                const idx = r * cols + c;
                if (!pActive[idx]) continue;

                const dx = pTx[idx] + halfDraw - sw.x;
                const dy = pTy[idx] + halfDraw - sw.y;
                const distSq = dx * dx + dy * dy;
                if (distSq >= radiusSq) continue;

                const dist = Math.sqrt(distSq);
                const falloff = 1 - dist / sw.radius;
                const smoothFalloff = falloff * falloff;
                const theta = sw.angle * smoothFalloff;

                const cosT = Math.cos(theta);
                const sinT = Math.sin(theta);
                const rx = dx * cosT - dy * sinT;
                const ry = dx * sinT + dy * cosT;

                waveDx[idx] += (dx - rx) / cellSize;
                waveDy[idx] += (dy - ry) / cellSize;

                const shimmer = smoothFalloff * Math.abs(sw.angle) * 16;
                waveLightR[idx] += shimmer;
                waveLightG[idx] += shimmer;
                waveLightB[idx] += shimmer;

                markTouched(idx);
            }
        }
    }
}

function scatterArea(mx, my, svx, svy, radius, strength) {
    const minCol = Math.max(0, Math.floor((mx - radius) / cellSize));
    const maxCol = Math.min(cols - 1, Math.ceil((mx + radius) / cellSize));
    const minRow = Math.max(0, Math.floor((my - radius) / cellSize));
    const maxRow = Math.min(rows - 1, Math.ceil((my + radius) / cellSize));
    const radiusSq = radius * radius;
    const halfDraw = drawSize * 0.5;

    for (let r = minRow; r <= maxRow; r++) {
        for (let c = minCol; c <= maxCol; c++) {
            const idx = r * cols + c;
            if (!pActive[idx]) continue;

            const dx = pX[idx] + halfDraw - mx;
            const dy = pY[idx] + halfDraw - my;
            const distSq = dx * dx + dy * dy;
            if (distSq >= radiusSq) continue;

            const dist = Math.sqrt(distSq) || 0.001;
            const falloff = 1 - dist / radius;
            const angle = Math.atan2(dy, dx) + (Math.random() - 0.5) * 0.9;
            const push = falloff * strength * (0.65 + Math.random() * 0.55);

            pVx[idx] = clamp(pVx[idx] + Math.cos(angle) * push + svx * falloff * 0.35, -28, 28);
            pVy[idx] = clamp(pVy[idx] + Math.sin(angle) * push + svy * falloff * 0.35, -28, 28);
            markDisturbed(idx);
        }
    }
}

function startTouchLoop() {
    if (hoverAnimId === null) {
        hoverAnimId = requestAnimationFrame(updateTouchEffects);
    }
}

function updateTouchEffects(now) {
    const hasWork = ripples.length > 0 || swirls.length > 0 || disturbedCount > 0;
    if (!isAssembled || !hasWork) {
        hoverAnimId = null;
        return;
    }

    if (ripples.length > 0) stepRipples();
    if (swirls.length > 0) stepSwirls(now || performance.now());

    frameBuf.set(settledBuf);

    // Apply zero-gap refraction & light waves for ripple / glow / vortex modes
    for (let k = 0; k < touchedCount; k++) {
        const idx = touchedCells[k];
        cellTouched[idx] = 0;

        const c = idx % cols;
        const r = (idx / cols) | 0;
        const sx = clamp(Math.round(c - waveDx[idx]), 0, cols - 1);
        const sy = clamp(Math.round(r - waveDy[idx]), 0, rows - 1);
        const lr = waveLightR[idx];
        const lg = waveLightG[idx];
        const lb = waveLightB[idx];

        waveDx[idx] = 0;
        waveDy[idx] = 0;
        waveLightR[idx] = 0;
        waveLightG[idx] = 0;
        waveLightB[idx] = 0;

        const sIdx = sy * cols + sx;
        if (!pActive[sIdx]) continue;

        const rr = clamp((pR[sIdx] + lr) | 0, 0, 255);
        const gg = clamp((pG[sIdx] + lg) | 0, 0, 255);
        const bb = clamp((pB[sIdx] + lb) | 0, 0, 255);
        stampRect(frameBuf, pTx[idx], pTy[idx], drawSize, packRGBA(rr, gg, bb, 255));
    }
    touchedCount = 0;

    // Soft-underlay scatter physics (keeps dimmed image behind particles instead of black tears)
    if (disturbedCount > 0) {
        for (let k = 0; k < disturbedCount; k++) {
            const idx = disturbedList[k];
            stampRect(frameBuf, pTx[idx], pTy[idx], drawSize, pShadowU32[idx]);
        }

        let writeIdx = 0;
        for (let k = 0; k < disturbedCount; k++) {
            const idx = disturbedList[k];
            const tx = pTx[idx];
            const ty = pTy[idx];

            const vx = (pVx[idx] + (tx - pX[idx]) * 0.09) * 0.86;
            const vy = (pVy[idx] + (ty - pY[idx]) * 0.09) * 0.86;
            const x = pX[idx] + vx;
            const y = pY[idx] + vy;

            pVx[idx] = vx;
            pVy[idx] = vy;
            pX[idx] = x;
            pY[idx] = y;

            if (Math.abs(tx - x) < 0.25 && Math.abs(ty - y) < 0.25 && Math.abs(vx) < 0.25 && Math.abs(vy) < 0.25) {
                pX[idx] = tx;
                pY[idx] = ty;
                pVx[idx] = 0;
                pVy[idx] = 0;
                pDisturbed[idx] = 0;
                stampRect(frameBuf, tx, ty, drawSize, pColorU32[idx]);
            } else {
                disturbedList[writeIdx++] = idx;
                stampRect(frameBuf, x, y, drawSize, pColorU32[idx]);
            }
        }
        disturbedCount = writeIdx;
    }

    if (ripples.length > 0 || swirls.length > 0 || disturbedCount > 0) {
        ctx.putImageData(frameImageData, 0, 0);
        hoverAnimId = requestAnimationFrame(updateTouchEffects);
    } else {
        hoverAnimId = null;
        frameBuf.set(settledBuf);
        ctx.putImageData(frameImageData, 0, 0);
    }
}

function getOrCreateSwirl(pointerId, x, y, isPress) {
    let sw = swirls.find((item) => item.pointerId === pointerId);
    const now = performance.now();
    if (!sw) {
        sw = {
            pointerId,
            x,
            y,
            angle: 0,
            targetAngle: isPress ? 1.55 : 0.65,
            radius: isPress ? 190 : 120,
            isPress,
            active: true,
            lastMove: now
        };
        swirls.push(sw);
    } else {
        sw.x = x;
        sw.y = y;
        sw.isPress = isPress;
        sw.targetAngle = isPress ? 1.55 : 0.65;
        sw.radius = isPress ? 190 : 120;
        sw.active = true;
        sw.lastMove = now;
    }
    return sw;
}

canvas.addEventListener("pointerdown", (e) => {
    if (!isAssembled || !cols || !rows) return;

    try {
        canvas.setPointerCapture?.(e.pointerId);
    } catch {}

    const pos = getCanvasCoords(e);
    const now = performance.now();
    activePointers.set(e.pointerId, { x: pos.x, y: pos.y });

    const touchMode = touchSelect.value;
    if (touchMode === "ripple" || touchMode === "glow") {
        spawnRipple(pos.x, pos.y, touchMode, true);
        lastSpawn = { x: pos.x, y: pos.y, t: now };
    } else if (touchMode === "vortex") {
        getOrCreateSwirl(e.pointerId, pos.x, pos.y, true);
    } else {
        scatterArea(pos.x, pos.y, 0, 0, Math.max(120, cellSize * 22), cellSize * 2.6);
    }

    startTouchLoop();
});

canvas.addEventListener("pointermove", (e) => {
    if (!isAssembled || !cols || !rows) return;

    const pos = getCanvasCoords(e);
    const active = activePointers.get(e.pointerId);
    const isPress = Boolean(active) || e.pointerType === "touch" || (e.buttons & 1) === 1;
    const now = performance.now();

    let svx = 0;
    let svy = 0;
    if (active) {
        svx = clamp(pos.x - active.x, -24, 24);
        svy = clamp(pos.y - active.y, -24, 24);
        active.x = pos.x;
        active.y = pos.y;
    }

    const touchMode = touchSelect.value;
    if (touchMode === "ripple" || touchMode === "glow") {
        const dist = Math.hypot(pos.x - lastSpawn.x, pos.y - lastSpawn.y);
        const minStep = isPress ? 24 : 36;
        if (dist >= minStep || now - lastSpawn.t >= 85) {
            spawnRipple(pos.x, pos.y, touchMode, isPress);
            lastSpawn = { x: pos.x, y: pos.y, t: now };
        }
    } else if (touchMode === "vortex") {
        getOrCreateSwirl(isPress ? e.pointerId : -1, pos.x, pos.y, isPress);
    } else {
        const radius = isPress ? Math.max(105, cellSize * 18) : Math.max(70, cellSize * 13);
        const strength = isPress ? Math.max(5, cellSize * 1.8) : Math.max(3, cellSize * 1.2);
        scatterArea(pos.x, pos.y, svx, svy, radius, strength);
    }

    startTouchLoop();
});

function releasePointer(e) {
    activePointers.delete(e.pointerId);
    for (const sw of swirls) {
        if (sw.pointerId === e.pointerId) {
            sw.active = false;
            sw.targetAngle = 0;
        }
    }
}

canvas.addEventListener("pointerup", releasePointer);
canvas.addEventListener("pointercancel", releasePointer);
canvas.addEventListener("pointerleave", () => {
    for (const sw of swirls) {
        if (!sw.isPress) {
            sw.active = false;
            sw.targetAngle = 0;
        }
    }
});

function toggleFullscreen() {
    if (!document.fullscreenElement) {
        document.documentElement.requestFullscreen?.().catch(() => {});
    } else {
        document.exitFullscreen?.().catch(() => {});
    }
}

function setHudVisible(visible) {
    hudEl.classList.toggle("is-hidden", !visible);
    showHudBtn.hidden = visible;
}

document.addEventListener("fullscreenchange", () => {
    fullscreenBtn.textContent = document.fullscreenElement ? "Exit Fullscreen" : "Fullscreen";
});

document.addEventListener("keydown", (e) => {
    const tag = e.target && e.target.tagName;
    if (tag === "INPUT" || tag === "SELECT" || tag === "BUTTON") return;

    if (e.key === "f" || e.key === "F") {
        toggleFullscreen();
    } else if (e.key === "h" || e.key === "H") {
        setHudVisible(hudEl.classList.contains("is-hidden"));
    } else if (e.key === "r" || e.key === "R") {
        startAnimation();
    }
});

fitSelect.addEventListener("change", () => {
    syncFocusVisibility();
    buildPortrait();
});
cropFocusInput.addEventListener("input", () => buildPortrait(true));
modeSelect.addEventListener("change", () => startAnimation());
pixelSizeSelect.addEventListener("change", () => buildPortrait());
gridToggleBtn.addEventListener("click", () => {
    showGrid = !showGrid;
    gridToggleBtn.textContent = showGrid ? "Grid: On" : "Grid: Off";
    buildPortrait(true);
});
replayBtn.addEventListener("click", () => startAnimation());
fullscreenBtn.addEventListener("click", toggleFullscreen);
hideHudBtn.addEventListener("click", () => setHudVisible(false));
showHudBtn.addEventListener("click", () => setHudVisible(true));

imageInput.addEventListener("change", (e) => {
    const file = e.target.files && e.target.files[0];
    if (!file) return;

    const reader = new FileReader();
    reader.onload = (event) => {
        const img = new Image();
        img.onload = () => {
            currentImage = img;
            buildPortrait();
        };
        img.onerror = () => showStatus("Could not decode the selected image.", true);
        img.src = event.target.result;
    };
    reader.readAsDataURL(file);
});

function loadDefaultImage(index = 0) {
    syncFocusVisibility();
    const src = DEFAULT_IMAGES[index];
    if (!src) {
        showStatus(
            'Could not load "myphoto.jpeg". Keep it next to index.html or click "Load Photo".',
            true
        );
        return;
    }

    const img = new Image();
    img.onload = () => {
        currentImage = img;
        buildPortrait();
    };
    img.onerror = () => loadDefaultImage(index + 1);
    img.src = src;
}

loadDefaultImage();
