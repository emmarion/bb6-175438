From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi lin3e1b_fastphi2 lin3s10_phi lin3s15_lift lin3s2_train lin3s9_uo.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s11_frame lin3s14_lmove lin3e0_sim7 lin3s10_lm lin3t_round lin3k_phi lin3e47_frame lin3s7_blk lin3s7_child lin3s8_chain.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e47_fast lin3c7_blk.
Definition phiONH2 (P : nat) (s : N) : list nat :=
  if (s =? 0)%N then (2 :: 2 :: dg (blkH2 P (lin3e0_fastphi.LpF P - 1)) ++ [0])%nat
  else if (s <=? lin3e0_fastphi.LpF P)%N then (2 :: 1 :: dg (blkH2 P (s - 1)) ++ [0])%nat
  else (2 :: 0 :: dg (blkH2 P (s - lin3e0_fastphi.LpF P - 1)) ++ [0])%nat.
Definition phiVO_hwNH2 (P : nat) (s : N) : list nat * list ps :=
  if (s =? 0)%N then ([2%nat], blkH2 P (lin3e0_fastphi.LpF P - 1))
  else if (s <=? lin3e0_fastphi.LpF P)%N then ([1%nat], blkH2 P (s - 1)) else ([0%nat], blkH2 P (s - lin3e0_fastphi.LpF P - 1)).
Definition phiFNH2 (Fm : fam) (s : N) : list nat * tailT :=
  match Fm with
  | FE P T => ((2 :: dg (blkH2 P s) ++ [0])%nat, T)
  | FO P T => (phiONH2 P s, T)
  | FVE P => (vbody [] (blkH2 P s), vtail (blkH2 P s))
  | FVO P => (vbody (fst (phiVO_hwNH2 P s)) (snd (phiVO_hwNH2 P s)), vtail (snd (phiVO_hwNH2 P s)))
  end.
Theorem phiFNH2_eq Fm s : phiFNH2 Fm s = lin3e1b_fastphi2.phiFNW2 Fm s.
Proof.
  destruct Fm as [P T|P T|P|P]; cbn [phiFNH2 lin3e1b_fastphi2.phiFNW2];
    unfold phiONH2, phiVO_hwNH2, lin3e1b_fastphi2.phiENW2, lin3e1b_fastphi2.phiONW2, lin3e1b_fastphi2.phiVENW2,
      lin3e1b_fastphi2.phiVONW2, lin3e1b_fastphi2.phiVO_hwNW2;
    rewrite ?blkH2_eq; exact eq_refl.
Qed.
Definition phiOptW2 (d : option (fam * N)) : option (list nat * tailT) :=
  match d with
  | Some (Fm, s) => if (famOKb Fm && N.leb s (lin3e0_fastphi.maxSNW Fm))%bool then Some (phiFNH2 Fm s) else None
  | None => None
  end.
Lemma phiOptW2_eq d : phiOptW2 d = phiOpt d.
Proof. destruct d as [[Fm s]|]; [|reflexivity]. cbn [phiOptW2 phiOpt]. rewrite lin3s10_phi.phiFNC_eq, phiFNH2_eq. reflexivity. Qed.
Definition mkvW2 (n : N) (L0 : list run) (Dg : list nat) (T : tailT) (R' : list run) : lmv :=
  let dec := decodeW Dg T in
  let P := lin3s2_train.memP Dg in
  LMV n L0 Dg T R' (enc Dg) dec (phiOptW2 dec) P (lin3s9_uo.memOKQ P Dg).
Lemma mkvW2_eq n L0 Dg T R' : mkvW2 n L0 Dg T R' = mkv n L0 Dg T R'.
Proof. unfold mkvW2, mkv. rewrite phiOptW2_eq. reflexivity. Qed.
Definition mklmvSW2 (c : rcfg) : option lmv :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7R RR with
      | Some (Dg, T, _ :: _ :: _) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some R' => Some (mkvW2 n L0 Dg T R')
        | None => None
        end
      | _ => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma mklmvSW2_eq c : mklmvSW2 c = mklmvS c.
Proof. destruct c as [[[q LL] s] RR]. unfold mklmvSW2, mklmvS. dmw ltac:(rewrite ?mkvW2_eq). Qed.
Definition liftSLvW2 (g : lmv -> smac) : lsmac :=
  fun x => match x with
  | ((c, Z), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmvSW2 c with
      | Some v => match g v (c, Z) with Some ((c', Z'), k) => Some (((c', Z'), ZL), k) | None => None end
      | None => None
      end
    else None
  end.
Lemma liftSLvW2_eq g g' x : (forall v sc, g' v sc = g v sc) -> liftSLvW2 g' x = liftSLv g x.
Proof.
  intro H. destruct x as [[c Z] ZL]. destruct c as [[[q LL] s] RR]. unfold liftSLvW2, liftSLv. rewrite mklmvSW2_eq.
  destruct (len2 LL); [|exact eq_refl]. destruct (mklmvS _) as [v|]; [|exact eq_refl]. rewrite H. exact eq_refl.
Qed.
Definition liftLRW2 (g : lmv -> rcfg -> option (rcfg * N)) (guard : lmv -> bool) : lsmac :=
  fun x => match x with
  | ((c, Z), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmvSW2 c with
      | Some v => if guard v then match g v c with Some (c', k) => Some (((c', Z), ZL), k) | None => None end else None
      | None => None
      end
    else None
  end.
Lemma liftLRW2_eq g g' guard x : (forall v c, g' v c = g v c) -> liftLRW2 g' guard x = lin3s15_lift.liftLR g guard x.
Proof.
  intro H. destruct x as [[c Z] ZL]. destruct c as [[[q LL] s] RR]. unfold liftLRW2, lin3s15_lift.liftLR. rewrite mklmvSW2_eq.
  destruct (len2 LL); [|reflexivity]. destruct (mklmvS _) as [v|]; [|reflexivity]. rewrite H. reflexivity.
Qed.
Definition anaEH2 (P : nat) (s : N) : option lin3s7_child.fstate :=
  let LP := lin3e0_fastphi.LpF P in
  if (s <? LP)%N then
    let W := blkH2 P s in
    let b := last W pA in
    if (Nat.ltb 0 P && nfb (removelast W) && isDDp b)%bool then Some (LP, true, s, sD W, b) else None
  else None.
Definition anaSH2 (P : nat) (s : N) : option lin3s7_child.fstate :=
  let LP := lin3e0_fastphi.LpF P in
  if (s =? 0)%N then None else
  let xm := (s <=? LP)%N in
  let rho := if xm then (s - 1)%N else (s - LP - 1)%N in
  if (rho <? LP)%N then
    let W := blkH2 P rho in
    let b := last W pA in
    if (Nat.ltb 0 P && nfb (removelast W) && isDDp b)%bool then Some (LP, xm, rho, sD W, b) else None
  else None.
Definition anaCH2 (F : fam) (s : N) : option lin3s7_child.fstate :=
  match F with FO P tE => anaSH2 P s | FE P tE => anaEH2 P s | _ => None end.
Lemma anaCH2_eq F s : anaCH2 F s = lin3s8_chain.anaC F s.
Proof.
  destruct F as [P []|P []|P|P]; try exact eq_refl; cbn [anaCH2 lin3s8_chain.anaC].
  - unfold anaEH2, lin3s8_chain.anaE. cbv zeta. rewrite !blkH2_eq. exact eq_refl.
  - unfold anaSH2, lin3s7_child.anaS. cbv zeta. rewrite !blkH2_eq. exact eq_refl.
Qed.
