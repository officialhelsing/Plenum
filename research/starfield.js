// Canvas animation from the Root homepage.
(() => {
    'use strict';
    const canvas = document.getElementById('starfield');
    const ctx = canvas.getContext('2d');
    if (!ctx) return;
    const motion = matchMedia('(min-width: 44.001rem) and (hover: hover) and (pointer: fine) and (prefers-reduced-motion: no-preference)');
    let frame = 0;
    function visible() {
        return document.documentElement.dataset.theme !== 'light' && !document.hidden;
    }

    let mouseX = window.innerWidth / 2;
    let mouseY = window.innerHeight / 2;
    let targetMouseX = mouseX;
    let targetMouseY = mouseY;

    let clickParticles = [];
    window.addEventListener('click', (e) => {
        if (!visible() || !motion.matches) return;
        for (let i = 0; i < 6; i++) {
            let angle = Math.random() * Math.PI * 2;
            let speed = Math.random() * 2 + 0.8;
            clickParticles.push({
                x: e.clientX,
                y: e.clientY,
                vx: Math.cos(angle) * speed,
                vy: Math.sin(angle) * speed,
                radius: Math.random() * 2 + 0.8,
                alpha: 0.9
            });
        }
    });

    window.addEventListener('mousemove', (e) => {
        if (!motion.matches) return;
        targetMouseX = e.clientX;
        targetMouseY = e.clientY;
    });


    function resizeCanvas() {
        if (distantStars.length && canvas.width === window.innerWidth && canvas.height === window.innerHeight) return;
        canvas.width = window.innerWidth;
        canvas.height = window.innerHeight;
        initDistantStars();
    }
    window.addEventListener('resize', () => {
        if (motion.matches && visible()) resizeCanvas();
    });

    let distantStars = [];
    let fastDriftStars = [];
    let shootingStars = [];

    function initDistantStars() {
        distantStars = [];
        fastDriftStars = [];
        const count = 220;
        const fastCount = 14;
        const paletteDark = ['#ffffff', '#ffffff', '#e0f2fe', '#fef3c7'];

        for (let i = 0; i < count; i++) {
            let tier = Math.random();
            let speedMultiplier = Math.pow(Math.random(), 4.2) * 8.0 + 0.005;
            let speed = (Math.random() * 0.15 + 0.001) * speedMultiplier;
            let angle = Math.PI * 0.75 + (Math.random() - 0.5) * 0.4;
            let vx = Math.cos(angle) * speed;
            let vy = Math.sin(angle) * speed;

            distantStars.push({
                x: Math.random() * canvas.width,
                y: Math.random() * canvas.height,
                radius: tier < 0.5 ? Math.random() * 0.45 + 0.2 : Math.random() * 0.7 + 0.3,
                alpha: tier < 0.5 ? Math.random() * 0.6 + 0.4 : Math.random() * 0.85 + 0.5,
                vx: vx,
                vy: vy,
                colorDark: paletteDark[Math.floor(Math.random() * paletteDark.length)]
            });
        }

        for (let i = 0; i < fastCount; i++) {
            let speedCurve = Math.random();
            let speed = speedCurve < 0.3 ? (Math.random() * 0.8 + 0.2) : (Math.random() * 4.5 + 0.6);
            let angle = Math.PI * 0.75 + (Math.random() - 0.5) * 0.35;
            let vx = Math.cos(angle) * speed;
            let vy = Math.sin(angle) * speed;

            fastDriftStars.push({
                x: Math.random() * canvas.width,
                y: Math.random() * canvas.height,
                radius: Math.random() * 0.8 + 0.3,
                alpha: Math.random() * 0.9 + 0.4,
                vx: vx,
                vy: vy,
                colorDark: paletteDark[Math.floor(Math.random() * paletteDark.length)]
            });
        }
    }

    function spawnShootingStar() {
        if (Math.random() < 0.004 && shootingStars.length < 1) {
            const angles = [Math.PI * 0.75, Math.PI * 0.85, Math.PI * 1.15, Math.PI];
            let travelAngle = angles[Math.floor(Math.random() * angles.length)] + (Math.random() - 0.5) * 0.4;
            let speed = Math.random() * 2.5 + 1.5;
            let vx = Math.cos(travelAngle) * speed;
            let vy = Math.sin(travelAngle) * speed;
            let startX = vx < 0 ? canvas.width + 150 : -150;
            let startY = Math.random() * (canvas.height * 0.6);

            shootingStars.push({ x: startX, y: startY, vx: vx, vy: vy, length: Math.random() * 250 + 150, opacity: 0.9 });
        }
    }

    function renderStars() {
        mouseX += (targetMouseX - mouseX) * 0.05;
        mouseY += (targetMouseY - mouseY) * 0.05;
        let parallaxOffsetX = (mouseX - window.innerWidth / 2) * 0.0001;
        let parallaxOffsetY = (mouseY - window.innerHeight / 2) * 0.0001;

        ctx.clearRect(0, 0, canvas.width, canvas.height);

        for (let s of distantStars) {
            s.x += s.vx + parallaxOffsetX;
            s.y += s.vy + parallaxOffsetY;
            if (s.x < -10) s.x = canvas.width + 10;
            if (s.x > canvas.width + 10) s.x = -10;
            if (s.y < -10) s.y = canvas.height + 10;
            if (s.y > canvas.height + 10) s.y = -10;

            ctx.save();
            ctx.globalAlpha = s.alpha;
            ctx.fillStyle = s.colorDark;
            ctx.beginPath();
            ctx.arc(s.x, s.y, s.radius, 0, Math.PI * 2);
            ctx.fill();
            ctx.restore();
        }

        for (let s of fastDriftStars) {
            s.x += s.vx + parallaxOffsetX * 2;
            s.y += s.vy + parallaxOffsetY * 2;
            if (s.x < -15) s.x = canvas.width + 15;
            if (s.x > canvas.width + 15) s.x = -15;
            if (s.y < -15) s.y = canvas.height + 15;
            if (s.y > canvas.height + 15) s.y = -15;

            ctx.save();
            ctx.globalAlpha = s.alpha;
            ctx.fillStyle = s.colorDark;
            ctx.beginPath();
            ctx.arc(s.x, s.y, s.radius, 0, Math.PI * 2);
            ctx.fill();
            ctx.restore();
        }

        spawnShootingStar();

        ctx.lineWidth = 1.0;
        ctx.lineCap = 'round';

        for (let i = clickParticles.length - 1; i >= 0; i--) {
            let p = clickParticles[i];
            p.x += p.vx;
            p.y += p.vy;
            p.alpha -= 0.025;

            ctx.save();
            ctx.globalAlpha = Math.max(0, p.alpha);
            ctx.fillStyle = '#ffffff';
            ctx.beginPath();
            ctx.arc(p.x, p.y, p.radius, 0, Math.PI * 2);
            ctx.fill();
            ctx.restore();

            if (p.alpha <= 0) clickParticles.splice(i, 1);
        }

        for (let i = shootingStars.length - 1; i >= 0; i--) {
            let s = shootingStars[i];
            s.x += s.vx;
            s.y += s.vy;
            s.opacity -= 0.003;

            ctx.save();
            ctx.globalAlpha = Math.max(0, s.opacity);
            let tailX = s.x - s.vx * 30;
            let tailY = s.y - s.vy * 30;
            let gradient = ctx.createLinearGradient(s.x, s.y, tailX, tailY);
            gradient.addColorStop(0, 'rgba(255, 255, 255, 1)');
            gradient.addColorStop(1, 'rgba(255, 255, 255, 0)');
            ctx.strokeStyle = gradient;
            ctx.beginPath();
            ctx.moveTo(s.x, s.y);
            ctx.lineTo(tailX, tailY);
            ctx.stroke();
            ctx.restore();

            if (s.opacity <= 0 || s.x < -300 || s.x > canvas.width + 300 || s.y > canvas.height + 200 || s.y < -100) {
                shootingStars.splice(i, 1);
            }
        }

        if (motion.matches) frame = requestAnimationFrame(renderStars);
    }

    function syncMotion() {
        cancelAnimationFrame(frame);
        frame = 0;
        if (!motion.matches) {
            // A fixed-size tile stays anchored when mobile browser bars change height.
            ctx.clearRect(0, 0, canvas.width, canvas.height);
            canvas.style.background = 'url("starfield-still.png") left top / 960px 960px repeat';
            return;
        }
        canvas.style.background = '';
        if (visible()) {
            resizeCanvas();
            renderStars();
        }
    }
    new MutationObserver(syncMotion).observe(document.documentElement, {attributes: true, attributeFilter: ['data-theme']});
    motion.addEventListener('change', syncMotion);
    document.addEventListener('visibilitychange', syncMotion);
    syncMotion();
})();
