From BusyCoq Require BB62.
From L3 Require lin3b2_fast lin3b2_rle lin3b2_sim lin3e0_fastphi lin3e0_sim7 lin3e1b_fastphi2 lin3e1b_sim8 lin3m3_chain lin3m3_child lin3m3_ovf lin3s4_guard lin3s4_iter lin3s5_absorb lin3s5_chain lin3s5_child lin3s5_vdesc lin3s6_fdesc lin3s7_blk lin3s7_cells lin3s7_child lin3s8_absorb lin3s8_chain lin3s9_chain lin3s9_flev lin3s9_fresh lin3s9_tok.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3s10_phi lin3r_round lin3s10_abs.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Definition usedWQC (Fm : fam) (s k : N) : N :=
  (3 * k + N.of_nat (lin3s5_absorb.cellsQ (phiFNC Fm (s - k))) - N.of_nat (lin3s5_absorb.cellsQ (phiFNC Fm s)))%N.
Lemma usedWQC_eq Fm s k : usedWQC Fm s k = lin3s5_vdesc.usedWQ Fm s k.
Proof. unfold usedWQC, lin3s5_vdesc.usedWQ. rewrite !phiFNC_eq. reflexivity. Qed.
Definition flevel10C (q : nat) (T : tailT) (s G : N) : option N :=
  if (tail_eqb T tE || tail_eqb T t1)%bool then
    match lin3s9_fresh.findp 64 1 q with
    | Some p =>
      if (s =? 2 * lin3e0_fastphi.LpF q - 2)%N then
        let b := lin3s9_fresh.freshB q p in if (b <=? G)%N then Some b else None
      else
        let b := (usedWQC (FO q T) s s + lin3s9_flev.cF q p)%N in if (b <=? G)%N then Some b else None
    | None => lin3s6_fdesc.flevel6 q T s G
    end
  else lin3s6_fdesc.flevel6 q T s G.
Lemma flevel10C_eq q T s G : flevel10C q T s G = lin3s9_flev.flevel10 q T s G.
Proof. unfold flevel10C, lin3s9_flev.flevel10. rewrite usedWQC_eq. reflexivity. Qed.
Fixpoint fdesc11C (fuel q : nat) (T : tailT) (s n G : N) (acc : list N) {struct fuel} : nat * N * N * N * list N :=
  match fuel with
  | O => (q, s, n, G, acc)
  | S f =>
    if Nat.leb 2 q then
      match flevel10C q T s G with
      | Some b => fdesc11C f (q - 1) T (2 * lin3e0_fastphi.LpF (q - 1) - 2)%N 2%N (G - b)%N (2%N :: lin3s9_tok.tokT q s n :: acc)
      | None => (q, s, n, G, acc)
      end
    else (q, s, n, G, acc)
  end.
Lemma fdesc11C_eq fuel : forall q T s n G acc, fdesc11C fuel q T s n G acc = lin3s9_flev.fdesc11 fuel q T s n G acc.
Proof.
  induction fuel as [|f IH]; intros q T s n G acc; [reflexivity|].
  cbn [fdesc11C lin3s9_flev.fdesc11]. rewrite flevel10C_eq.
  destruct (Nat.leb 2 q); [|reflexivity]. destruct (lin3s9_flev.flevel10 q T s G); [apply IH|reflexivity].
Qed.
Definition canonFC (X : list lin3r_round.rt) (T : tailT) : option (fam * N) :=
  match lin3m3_child.rt2dg X 0 with
  | Some Dl =>
    match lin3e0_sim7.decodeW Dl T with
    | Some (Fm, sm) =>
      if (famOKb Fm && (sm <=? lin3e0_fastphi.maxSNW Fm)%N &&
          rts_eqb X (enc (fst (phiFNC Fm sm))) && tail_eqb T (snd (phiFNC Fm sm)))%bool
      then Some (Fm, sm) else None
    | None => None
    end
  | None => None
  end.
Lemma canonFC_eq X T : canonFC X T = lin3m3_chain.canonF X T.
Proof.
  unfold canonFC, lin3m3_chain.canonF. destruct (lin3m3_child.rt2dg X 0); [|reflexivity].
  destruct (lin3e0_sim7.decodeW _ T) as [[Fm sm]|]; [|reflexivity]. rewrite phiFNC_eq. reflexivity.
Qed.
Fixpoint itlC (fuel : nat) (X : list lin3r_round.rt) (T : tailT) (G : N) (k u : nat) {struct fuel}
  : list lin3r_round.rt * tailT * nat * nat :=
  match fuel with
  | O => (X, T, k, u)
  | S f =>
    match roundT X T with
    | Some (Y, T', c) =>
      if (N.of_nat (u + c) <=? G)%N then
        match (if ((k <? 4) || (k mod 32 =? 0))%bool then canonFC Y T' else None) with
        | Some _ => (Y, T', S k, u + c)
        | None => itlC f Y T' G (S k) (u + c)
        end
      else (X, T, k, u)
    | None => (X, T, k, u)
    end
  end.
Lemma itlC_eq fuel : forall X T G k u, itlC fuel X T G k u = lin3s4_iter.itl fuel X T G k u.
Proof.
  induction fuel as [|f IH]; intros X T G k u; [reflexivity|]. cbn [itlC lin3s4_iter.itl].
  destruct (roundT X T) as [[[Y T'] c]|]; [|reflexivity].
  destruct (N.of_nat (u + c) <=? G)%N; [|reflexivity].
  destruct ((k <? 4) || (k mod 32 =? 0))%bool; [rewrite canonFC_eq|];
    [destruct (lin3m3_chain.canonF Y T'); [reflexivity|apply IH]|apply IH].
Qed.
Definition anaAC (Fm : fam) (s : N) : option lin3s7_child.fstate :=
  match lin3s8_absorb.famPT Fm with
  | Some P =>
    let LP := lin3e0_fastphi.LpF P in
    let V := (s + 1)%N in
    let xr := match Fm with
              | FO _ _ => if (V <=? LP)%N then (true, (V - 1)%N) else (false, (V - LP - 1)%N)
              | _ => (true, V)
              end in
    let xm := fst xr in let rho := snd xr in
    if ((rho <? LP)%N && (lin3s8_absorb.vOf Fm xm LP rho =? V)%N && Nat.leb 2 P)%bool then
      let W := blkS P rho in
      if (lin3s7_blk.nfb (removelast W) && lin3s8_absorb.isDp (last W pA))%bool
      then Some (LP, xm, rho, lin3s7_blk.sD W, pDp) else None
    else None
  | None => None
  end.
Lemma anaAC_eq Fm s : anaAC Fm s = lin3s8_absorb.anaA Fm s.
Proof. unfold anaAC, lin3s8_absorb.anaA. destruct (lin3s8_absorb.famPT Fm); [|reflexivity]. cbv zeta. rewrite !blkS_eq. reflexivity. Qed.
Definition absFC (Fm : fam) (a : lin3s7_child.fstate) (R : list lin3b2_rle.run)
  : option (N * fam * N * lin3s7_child.fstate * list lin3b2_rle.run) :=
  let '(LP, xm, rho, Dv, b) := a in
  match lin3s8_absorb.famPT Fm with
  | Some P =>
    match R with
    | (S0, G) :: (S1, m) :: (S0, H) :: R' =>
      if ((m =? 6)%N && (4 <=? H)%N && (2 <=? P)%nat && lin3s8_absorb.isDp b)%bool then
        match fastStep8L P rho Dv pDp (G + 4) with
        | Some (k1, rho2, D2) =>
          let LP2 := (4 * LP + 1)%N in
          Some ((3 * k1)%N, lin3s8_absorb.famS Fm, (lin3s8_absorb.vOf (lin3s8_absorb.famS Fm) xm LP2 rho2 - 1)%N,
                (LP2, xm, rho2, D2, pDp), lin3b2_rle.pushn S0 (H - 4) R')
        | None => None
        end
      else None
    | _ => None
    end
  | None => None
  end.
Lemma absFC_eq Fm a R : absFC Fm a R = lin3s8_absorb.absF Fm a R.
Proof.
  destruct a as [[[[LP xm] rho] Dv] b]. unfold absFC, lin3s8_absorb.absF.
  destruct (lin3s8_absorb.famPT Fm); [|reflexivity].
  destruct R as [|[[] G] [|[[] m] [|[[] H] R']]]; try reflexivity.
  destruct (_ && _)%bool; [|reflexivity]. rewrite fastStep8L_eq. reflexivity.
Qed.
Definition absOC (Fm : fam) (a : option lin3s7_child.fstate) (R : list lin3b2_rle.run) :=
  match a with Some a0 => absFC Fm a0 R | None => None end.
Lemma absOC_eq Fm a R : absOC Fm a R = lin3s8_absorb.absO Fm a R.
Proof. destruct a; [apply absFC_eq|reflexivity]. Qed.
Fixpoint absorbLoop8C (fu fuel : nat) (Fm : fam) (s : N) (a : option lin3s7_child.fstate) (n : N) (R : list lin3b2_rle.run)
  (st : nat) : fam * N * N * list lin3b2_rle.run * nat :=
  match fuel with
  | O => (Fm, s, n, R, st)
  | S f =>
    match absOC Fm a R with
    | Some (inc, F2, s2, a2, R2) => absorbLoop8C fu f F2 s2 (Some a2) (n + inc)%N R2 (S st)
    | None =>
      match lin3s5_absorb.absorbStep3 fu Fm s (phiFNC Fm s) ((-2)%Z, 0%Z) R with
      | Some (inc, F2, s2, _, _, R2) => absorbLoop8C fu f F2 s2 (anaAC F2 s2) (n + inc)%N R2 (S st)
      | None => (Fm, s, n, R, st)
      end
    end
  end.
Lemma absorbLoop8C_eq fu fuel : forall Fm s a n R st,
  absorbLoop8C fu fuel Fm s a n R st = lin3s8_absorb.absorbLoop8 fu fuel Fm s a n R st.
Proof.
  induction fuel as [|f IH]; intros Fm s a n R st; [reflexivity|]. cbn [absorbLoop8C lin3s8_absorb.absorbLoop8].
  rewrite absOC_eq.
  destruct (lin3s8_absorb.absO Fm a R) as [[[[[inc F2] s2] a2] R2]|]; [apply IH|].
  rewrite phiFNC_eq.
  destruct (lin3s5_absorb.absorbStep3 _ _ _ _ _ R) as [[[[[[inc F2] s2] x] y] R2]|]; [|reflexivity].
  rewrite anaAC_eq. apply IH.
Qed.
Definition anaEC (P : nat) (s : N) : option lin3s7_child.fstate :=
  let LP := lin3e0_fastphi.LpF P in
  if (s <? LP)%N then
    let W := blkS P s in
    let b := last W pA in
    if ((0 <? P)%nat && lin3s7_blk.nfb (removelast W) && lin3s7_child.isDDp b)%bool
    then Some (LP, true, s, lin3s7_blk.sD W, b) else None
  else None.
Lemma anaEC_eq P s : anaEC P s = lin3s8_chain.anaE P s.
Proof. unfold anaEC, lin3s8_chain.anaE. cbv zeta. rewrite !blkS_eq. reflexivity. Qed.
Definition anaSC (P : nat) (s : N) : option lin3s7_child.fstate :=
  let LP := lin3e0_fastphi.LpF P in
  if (s =? 0)%N then None else
  let xm := (s <=? LP)%N in
  let rho := if xm then (s - 1)%N else (s - LP - 1)%N in
  if (rho <? LP)%N then
    let W := blkS P rho in
    let b := last W pA in
    if ((0 <? P)%nat && lin3s7_blk.nfb (removelast W) && lin3s7_child.isDDp b)%bool
    then Some (LP, xm, rho, lin3s7_blk.sD W, b) else None
  else None.
Lemma anaSC_eq P s : anaSC P s = lin3s7_child.anaS P s.
Proof. unfold anaSC, lin3s7_child.anaS. cbv zeta. rewrite !blkS_eq. reflexivity. Qed.
Definition anaCC (Fm : fam) (s : N) : option lin3s7_child.fstate :=
  match Fm with
  | FE P tE => anaEC P s
  | FO P tE => anaSC P s
  | _ => None
  end.
Lemma anaCC_eq Fm s : anaCC Fm s = lin3s8_chain.anaC Fm s.
Proof. destruct Fm as [P []|P []|P|P]; cbn [anaCC lin3s8_chain.anaC]; rewrite ?anaEC_eq, ?anaSC_eq; reflexivity. Qed.
Fixpoint refine8C (fuel : nat) (Fm : fam) (s g k : N) (cs : nat) {struct fuel} : option (N * (list nat * tailT) * N) :=
  match fuel with
  | O => None
  | S f =>
    if (k =? 0)%N then None else
    let PS := phiFNC Fm (s - k) in
    let u := (3 * k + N.of_nat (lin3b2_fast.cellsP PS) - N.of_nat cs)%N in
    if (u <=? g)%N then Some (k, PS, u) else refine8C f Fm s g (k - ((u - g) / 3 + 1))%N cs
  end.
Lemma refine8C_eq fuel : forall Fm s g k cs, refine8C fuel Fm s g k cs = lin3e1b_sim8.refine8 fuel Fm s g k cs.
Proof.
  induction fuel as [|f IH]; intros Fm s g k cs; [reflexivity|]. cbn [refine8C lin3e1b_sim8.refine8].
  destruct (k =? 0)%N; [reflexivity|]. cbv zeta. rewrite phiFNC_eq, IH. reflexivity.
Qed.
Definition choose8C (Fm : fam) (s : N) (cs : nat) (R' : list lin3b2_rle.run) : option (N * (list nat * tailT) * N) :=
  match lin3b2_sim.avail R' with
  | Some g => refine8C 6 Fm s g (N.min s (g / 3)) cs
  | None => let PS := phiFNC Fm 0 in Some (s, PS, (3 * s + N.of_nat (lin3b2_fast.cellsP PS) - N.of_nat cs)%N)
  end.
Lemma choose8C_eq Fm s cs R' : choose8C Fm s cs R' = lin3e1b_sim8.choose8 Fm s cs R'.
Proof. unfold choose8C, lin3e1b_sim8.choose8. destruct (lin3b2_sim.avail R'); [apply refine8C_eq|]. rewrite phiFNC_eq. reflexivity. Qed.
Definition WOvC (Pb : nat) : list Sym :=
  [S1;S1;S1;S1;S1;S1;S1] ++ flat (enc (dg (blkS Pb (lin3e0_fastphi.LpF Pb - 1)) ++ [0%nat])).
Lemma WOvC_eq Pb : WOvC Pb = lin3m3_ovf.WOvN Pb.
Proof. unfold WOvC, lin3m3_ovf.WOvN. rewrite blkS_fast. reflexivity. Qed.
Definition cellsFNC (Fm : fam) (s : N) : nat := (rl (enc (fst (phiFNC Fm s))) + tlen (snd (phiFNC Fm s)))%nat.
Lemma cellsFNC_eq Fm s : cellsFNC Fm s = cellsFN Fm s.
Proof. unfold cellsFNC, cellsFN. rewrite phiFNC_eq, lin3e1b_fastphi2.phiFNW2_eq. reflexivity. Qed.
Definition usedFNC (Fm : fam) (s k : N) : N := (3 * k + N.of_nat (cellsFNC Fm (s - k)) - N.of_nat (cellsFNC Fm s))%N.
Lemma usedFNC_eq Fm s k : usedFNC Fm s k = usedFN Fm s k.
Proof. unfold usedFNC, usedFN. rewrite !cellsFNC_eq. reflexivity. Qed.
Definition cOvNC (Pb : nat) : nat := match roundT (enc (phiENC Pb 0)) tE with Some (_, _, c) => c | None => 0%nat end.
Lemma cOvNC_eq Pb : cOvNC Pb = lin3m3_ovf.cOvN Pb.
Proof. unfold cOvNC, lin3m3_ovf.cOvN. rewrite phiENC_eq. reflexivity. Qed.
Definition usedOvC (Pb : nat) (rho : N) : N := (usedFNC (FE Pb tE) rho rho + N.of_nat (cOvNC Pb))%N.
Lemma usedOvC_eq Pb rho : usedOvC Pb rho = lin3m3_ovf.usedOv Pb rho.
Proof. unfold usedOvC, lin3m3_ovf.usedOv. rewrite usedFNC_eq, cOvNC_eq. reflexivity. Qed.
Definition usedPC (Fm : fam) (s k : N) (c0 : nat) : N :=
  (3 * k + N.of_nat (lin3b2_fast.cellsP (phiFNC Fm (s - k))) - N.of_nat c0)%N.
Lemma usedPC_eq Fm s k c0 : usedPC Fm s k c0 = lin3s5_absorb.usedP Fm s k c0.
Proof. unfold usedPC, lin3s5_absorb.usedP. rewrite phiFNC_eq. reflexivity. Qed.
Fixpoint kdownFC (fuel : nat) (Fm : fam) (s G : N) (c0 : nat) (k : N) {struct fuel} : N :=
  match fuel with
  | O => k
  | S f => let u := usedPC Fm s k c0 in
           if (u <=? G)%N then k else if (k =? 0)%N then k else kdownFC f Fm s G c0 (k - ((u - G) / 3 + 1))%N
  end.
Lemma kdownFC_eq fuel : forall Fm s G c0 k, kdownFC fuel Fm s G c0 k = lin3s5_absorb.kdownF fuel Fm s G c0 k.
Proof. induction fuel as [|f IH]; intros; [reflexivity|]. cbn [kdownFC lin3s5_absorb.kdownF]. rewrite usedPC_eq, IH. reflexivity. Qed.
Fixpoint kupFC (fuel : nat) (Fm : fam) (s G : N) (c0 : nat) (k : N) {struct fuel} : N :=
  match fuel with
  | O => k
  | S f => if (s <=? k)%N then k else if (usedPC Fm s (k + 1) c0 <=? G)%N then kupFC f Fm s G c0 (k + 1)%N else k
  end.
Lemma kupFC_eq fuel : forall Fm s G c0 k, kupFC fuel Fm s G c0 k = lin3s5_absorb.kupF fuel Fm s G c0 k.
Proof. induction fuel as [|f IH]; intros; [reflexivity|]. cbn [kupFC lin3s5_absorb.kupF]. rewrite usedPC_eq, IH. reflexivity. Qed.
Definition jumpFC (fu : nat) (Fm : fam) (s G : N) : N :=
  let c0 := lin3b2_fast.cellsP (phiFNC Fm s) in
  kupFC 8 Fm s G c0 (kdownFC fu Fm s G c0 (N.min s ((G + N.of_nat c0) / 3))).
Lemma jumpFC_eq fu Fm s G : jumpFC fu Fm s G = lin3s5_absorb.jumpF fu Fm s G.
Proof. unfold jumpFC, lin3s5_absorb.jumpF. rewrite phiFNC_eq, kdownFC_eq, kupFC_eq. reflexivity. Qed.
Definition canonF3C (X : list lin3r_round.rt) (T : tailT) : option (fam * N * (list nat * tailT)) :=
  match lin3s5_child.rt2dgA X 0 [] with
  | Some Dl =>
    match lin3e0_sim7.decodeW Dl T with
    | Some (Fm, sm) =>
      if (famOKb Fm && (sm <=? lin3e0_fastphi.maxSNW Fm)%N)%bool then
        let PS := phiFNC Fm sm in
        if (rts_eqb X (enc (fst PS)) && tail_eqb T (snd PS))%bool then Some (Fm, sm, PS) else None
      else None
    | None => None
    end
  | None => None
  end.
Lemma canonF3C_eq X T : canonF3C X T = lin3s5_absorb.canonF3 X T.
Proof.
  unfold canonF3C, lin3s5_absorb.canonF3. destruct (lin3s5_child.rt2dgA X 0 []); [|reflexivity].
  destruct (lin3e0_sim7.decodeW _ T) as [[Fm sm]|]; [|reflexivity]. rewrite phiFNC_eq. reflexivity.
Qed.
Fixpoint canonStrideFC (w fuel : nat) (X : list lin3r_round.rt) (T : tailT) (k : nat) {struct fuel} : option nat :=
  match canonF3C X T with
  | Some _ => Some k
  | None => match fuel with
            | O => None
            | S f => match iterC w X T with Some (Y, T', _) => canonStrideFC w f Y T' (k + w) | None => None end
            end
  end.
Lemma canonStrideFC_eq w fuel : forall X T k, canonStrideFC w fuel X T k = lin3s5_chain.canonStrideF w fuel X T k.
Proof.
  induction fuel as [|f IH]; intros X T k; cbn [canonStrideFC lin3s5_chain.canonStrideF]; rewrite canonF3C_eq;
    [reflexivity|]. destruct (lin3s5_absorb.canonF3 X T); [reflexivity|].
  destruct (iterC w X T) as [[[Y T'] x]|]; [apply IH|reflexivity].
Qed.
Definition cstepChkK3C (fc : nat) (k : N) (Fm : fam) (s : N) (R : list lin3b2_rle.run)
  : option (N * nat * fam * N * list lin3b2_rle.run) :=
  match R with
  | (S0, G) :: R1 =>
    let gc := (G - usedWQC Fm s k)%N in
    if ((k <=? s)%N && (usedWQC Fm s k <=? G)%N && (gc <=? 64)%N)%bool then
      match lin3m3_chain.wtake R1 [] with
      | Some (w, h, R') =>
        let PS := phiFNC Fm (s - k) in
        let cells := tc (snd PS) ++ repeat S0 (N.to_nat gc) ++ w in
        match lin3m3_chain.tokz cells 0 [] with
        | Some (Y, T') =>
          if lin3m3_chain.sym_list_eqb (flat Y ++ tc T') cells then
            match canonStrideFC 1 fc (enc (fst PS) ++ Y) T' 0 with
            | Some k2 =>
              match iterC k2 (enc (fst PS) ++ Y) T' with
              | Some (Z, T'', u) =>
                if (N.of_nat u <=? h)%N then
                  match canonF3C Z T'' with
                  | Some (F2, s2, _) => Some ((3 * k + 3 * N.of_nat k2)%N, 0%nat, F2, s2, lin3b2_rle.pushn S0 (h - N.of_nat u) R')
                  | None => None
                  end
                else None
              | None => None
              end
            | None => None
            end
          else None
        | None => None
        end
      | None => None
      end
    else None
  | _ => None
  end.
Lemma cstepChkK3C_eq fc k Fm s R : cstepChkK3C fc k Fm s R = lin3s5_chain.cstepChkK3 fc k Fm s R.
Proof.
  unfold cstepChkK3C, lin3s5_chain.cstepChkK3. destruct R as [|[[] G] R1]; try reflexivity.
  rewrite !usedWQC_eq. destruct (_ && _ && _)%bool; [|reflexivity].
  destruct (lin3m3_chain.wtake R1 []) as [[[w h] R']|]; [|reflexivity]. cbv zeta. rewrite phiFNC_eq.
  destruct (lin3m3_chain.tokz _ 0 []) as [[Y T']|]; [|reflexivity].
  destruct (lin3m3_chain.sym_list_eqb _ _); [|reflexivity]. rewrite canonStrideFC_eq.
  destruct (lin3s5_chain.canonStrideF _ _ _ _ _) as [k2|]; [|reflexivity].
  destruct (iterC k2 _ T') as [[[Z T''] u]|]; [|reflexivity].
  destruct (N.of_nat u <=? h)%N; [|reflexivity]. rewrite canonF3C_eq. reflexivity.
Qed.
Definition cstepStep3GC (fu fc : nat) (Fm : fam) (s : N) (R : list lin3b2_rle.run)
  : option (N * nat * fam * N * list lin3b2_rle.run) :=
  match R with
  | (S0, G) :: R1 => if lin3s4_guard.rshort 64 R1 then cstepChkK3C fc (jumpFC fu Fm s G) Fm s R else None
  | _ => None
  end.
Lemma cstepStep3GC_eq fu fc Fm s R : cstepStep3GC fu fc Fm s R = lin3s9_chain.cstepStep3G fu fc Fm s R.
Proof.
  unfold cstepStep3GC, lin3s9_chain.cstepStep3G, lin3s5_chain.cstepStep3.
  destruct R as [|[[] G] R1]; try reflexivity. destruct (lin3s4_guard.rshort 64 R1); [|reflexivity].
  rewrite cstepChkK3C_eq, jumpFC_eq. reflexivity.
Qed.
Definition chFC (P : nat) (f : lin3s7_child.fstate) (R : list lin3b2_rle.run) : option (N * lin3s7_child.fstate * list lin3b2_rle.run) :=
  let '(LP, xm, rho, Dv, b) := f in
  match R with
  | (S0, G) :: (S1, m) :: (S0, h) :: R' =>
    if ((m =? 6)%N && (8 <? h)%N)%bool then
      match fastStep8L P rho Dv b G with
      | Some (k1, rho2, D2) => Some ((3 * k1)%N, ((4 * LP + 1)%N, xm, rho2, D2, pDp), lin3b2_rle.pushn S0 h R')
      | None => None
      end
    else None
  | _ => None
  end.
Lemma chFC_eq P f R : chFC P f R = lin3s8_chain.chF P f R.
Proof.
  destruct f as [[[[LP xm] rho] Dv] b]. unfold chFC, lin3s8_chain.chF.
  destruct R as [|[[] G] [|[[] m] [|[[] h] R']]]; try reflexivity.
  destruct (_ && _)%bool; [|reflexivity]. rewrite fastStep8L_eq. reflexivity.
Qed.
Definition chOC (Fm : fam) (f : option lin3s7_child.fstate) (R : list lin3b2_rle.run)
  : option (N * fam * N * lin3s7_child.fstate * list lin3b2_rle.run) :=
  match Fm, f with
  | FO P tE, Some f0 =>
    match chFC P f0 R with
    | Some (inc, f2, R2) => let '(LP2, xm2, rho2, _, _) := f2 in Some (inc, FO (S P) tE, lin3s7_cells.sOf xm2 LP2 rho2, f2, R2)
    | None => None
    end
  | FE P tE, Some f0 =>
    match chFC P f0 R with
    | Some (inc, f2, R2) => let '(LP2, xm2, rho2, _, _) := f2 in Some (inc, FE (S P) tE, rho2, f2, R2)
    | None => None
    end
  | _, _ => None
  end.
Lemma chOC_eq Fm f R : chOC Fm f R = lin3s8_chain.chO Fm f R.
Proof. unfold chOC, lin3s8_chain.chO. destruct Fm as [P []|P []|P|P]; destruct f; rewrite ?chFC_eq; reflexivity. Qed.
Fixpoint chainLoop9C (fu fc fuel : nat) (Fm : fam) (s : N) (f : option lin3s7_child.fstate) (n : N)
  (R : list lin3b2_rle.run) (st : nat) {struct fuel} : fam * N * N * list lin3b2_rle.run * nat :=
  match fuel with
  | O => (Fm, s, n, R, st)
  | S fl =>
    match chOC Fm f R with
    | Some (inc, F2, s2, f2, R2) => chainLoop9C fu fc fl F2 s2 (Some f2) (n + inc)%N R2 (S st)
    | None =>
      match cstepStep3GC fu fc Fm s R with
      | Some (inc, _, F2, s2, R2) => chainLoop9C fu fc fl F2 s2 (anaCC F2 s2) (n + inc)%N R2 (S st)
      | None => (Fm, s, n, R, st)
      end
    end
  end.
Lemma chainLoop9C_eq fu fc fuel : forall Fm s f n R st,
  chainLoop9C fu fc fuel Fm s f n R st = lin3s9_chain.chainLoop9 fu fc fuel Fm s f n R st.
Proof.
  induction fuel as [|fl IH]; intros Fm s f n R st; [reflexivity|]. cbn [chainLoop9C lin3s9_chain.chainLoop9].
  rewrite chOC_eq. destruct (lin3s8_chain.chO Fm f R) as [[[[[inc F2] s2] f2] R2]|]; [apply IH|].
  rewrite cstepStep3GC_eq.
  destruct (lin3s9_chain.cstepStep3G fu fc Fm s R) as [[[[[inc x] F2] s2] R2]|]; [|reflexivity].
  rewrite anaCC_eq. apply IH.
Qed.
