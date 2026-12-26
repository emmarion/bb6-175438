From Coq Require Import Lia. Unset Lia Cache. Unset Nia Cache.
(* lin3z09: text and proofs of lin3z04_h2.v over the word map lin3z09_blk.blkY (constant work per letter); same theorems.
   For L3 = 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s4_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s14_rsim lin3s19_end lin3s20_front lin3s20_junc lin3s21_fold.
From L3 Require Import lin3e0_sim7 lin3s10_lm lin3s14_rmac1 lin3s14_rmac2 lin3s14_rsweep lin3s14_rfdesc lin3s14_chain lin3s14_fb lin3s14_sim lin3s16_sim lin3s17_sim lin3s18_vdesc lin3s15_sim.
From L3 Require Import lin3r_rules lin3b2_walk lin3b2_shift lin3s11_sim lin3s11_chain lin3s13_ms48 lin3r_round lin3t_round lin3k_phi lin3b2_fast.
From L3 Require lin3s4_ident lin3s4_iter lin3s10_core lin3s10_phi lin3e4_loc lin3e4_memo scout1_wlift lin3m3_chain lin3r17_abs lin3s16_abs lin3s16_ctrain lin3e11_left lin3s15_lift lin3s11_abs lin3s5_absorb lin3r4_loc lin3s12_sim lin3s12_sweep lin3s4_sweep3 lin3s6_guard lin3r4_win lin3r3_macro lin3s3_vdesc lin3s3_ret lin3e0_sim lin3e1b_sim8 lin3e1b_sim9 lin3e1b_fastphi2 lin3s5_vdesc lin3s8_chain lin3s9_chain lin3s9_fresh lin3s9_flev lin3s9_tok lin3s14_ffast lin3s14_fdesc lin3s2_train lin3s9_uo lin3s5_chain.
From L3 Require Import lin3s17_cross lin3t_rules lin3e12_ret lin3e17_ret lin3e9_unit lin3e9_inv lin3e9_ret lin3e12_place lin3e20_zone lin3e20_asc lin3e11_left.
From L3 Require Import lin3s22_ident lin3s13_fdacc lin3s22_once lin3e44_reach lin3e46_kern lin3e46_reach lin3e47_chain lin3e47_frame.
From L3 Require Import lin3s14_ffast lin3s14_fdesc lin3s11_train.
From L3 Require lin3c4_cdiv.
From L3 Require Import lin3r13_tlaw lin3r13_train lin3r14_win lin3r14_train lin3r14_mf lin3s7_blk lin3s7_cells lin3s7_child lin3s8_bor lin3s8_chain lin3s8_absorb.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Set Warnings "-abstract-large-number".
From L3 Require Import lin3e47_fast lin3c6_fast lin3c6_eng lin3z09_blk.
From L3 Require Import lin3z09_reg.


Definition phiONH2 (P : nat) (s : N) : list nat :=
  if (s =? 0)%N then (2 :: 2 :: dg (blkY P (lin3e0_fastphi.LpF P - 1)) ++ [0])%nat
  else if (s <=? lin3e0_fastphi.LpF P)%N then (2 :: 1 :: dg (blkY P (s - 1)) ++ [0])%nat
  else (2 :: 0 :: dg (blkY P (s - lin3e0_fastphi.LpF P - 1)) ++ [0])%nat.
Definition phiVO_hwNH2 (P : nat) (s : N) : list nat * list ps :=
  if (s =? 0)%N then ([2%nat], blkY P (lin3e0_fastphi.LpF P - 1))
  else if (s <=? lin3e0_fastphi.LpF P)%N then ([1%nat], blkY P (s - 1)) else ([0%nat], blkY P (s - lin3e0_fastphi.LpF P - 1)).
Definition phiFNH2 (Fm : fam) (s : N) : list nat * tailT :=
  match Fm with
  | FE P T => ((2 :: dg (blkY P s) ++ [0])%nat, T)
  | FO P T => (phiONH2 P s, T)
  | FVE P => (vbody [] (blkY P s), vtail (blkY P s))
  | FVO P => (vbody (fst (phiVO_hwNH2 P s)) (snd (phiVO_hwNH2 P s)), vtail (snd (phiVO_hwNH2 P s)))
  end.
Theorem phiFNH2_eq Fm s : phiFNH2 Fm s = lin3e1b_fastphi2.phiFNW2 Fm s.
Proof.
  destruct Fm as [P T|P T|P|P]; cbn [phiFNH2 lin3e1b_fastphi2.phiFNW2];
    unfold phiONH2, phiVO_hwNH2, lin3e1b_fastphi2.phiENW2, lin3e1b_fastphi2.phiONW2, lin3e1b_fastphi2.phiVENW2,
      lin3e1b_fastphi2.phiVONW2, lin3e1b_fastphi2.phiVO_hwNW2;
    rewrite ?blkY_W2; exact eq_refl.
Qed.

Definition phiOptW2 (d : option (fam * N)) : option (list nat * tailT) :=
  match d with
  | Some (Fm, s) => if (famOKb Fm && N.leb s (lin3e0_fastphi.maxSNW Fm))%bool then Some (phiFNH2 Fm s) else None
  | None => None
  end.
Lemma phiOptW2_eq d : phiOptW2 d = phiOpt d.
Proof. destruct d as [[Fm s]|]; [|reflexivity]. cbn [phiOptW2 phiOpt]. rewrite lin3s10_phi.phiFNC_eq, phiFNH2_eq. reflexivity. Qed.
Definition mkvW2 (n : N) (L0 : list run) (Dg : list nat) (T : tailT) (R' : list run) : lmv :=
  let dec := decodeY Dg T in
  let P := lin3s2_train.memP Dg in
  LMV n L0 Dg T R' (enc Dg) dec (phiOptW2 dec) P (memY P Dg).
Lemma mkvW2_eq n L0 Dg T R' : mkvW2 n L0 Dg T R' = mkv n L0 Dg T R'.
Proof. unfold mkvW2, mkv. rewrite phiOptW2_eq, decodeY_eq, memY_eq. reflexivity. Qed.
Definition mklmvSW2 (c : rcfg) : option lmv :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parseRY RR with
      | Some (Dg, T, _ :: _ :: _) =>
        match strip (regR Dg T) RR with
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
Proof. destruct c as [[[q LL] s] RR]. unfold mklmvSW2, mklmvS. rewrite parseRY_eq. dmw ltac:(rewrite ?mkvW2_eq, ?regR_eq). Qed.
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
    let W := blkY P s in
    let b := last W pA in
    if (Nat.ltb 0 P && nfb (removelast W) && isDDp b)%bool then Some (LP, true, s, sD W, b) else None
  else None.
Definition anaSH2 (P : nat) (s : N) : option lin3s7_child.fstate :=
  let LP := lin3e0_fastphi.LpF P in
  if (s =? 0)%N then None else
  let xm := (s <=? LP)%N in
  let rho := if xm then (s - 1)%N else (s - LP - 1)%N in
  if (rho <? LP)%N then
    let W := blkY P rho in
    let b := last W pA in
    if (Nat.ltb 0 P && nfb (removelast W) && isDDp b)%bool then Some (LP, xm, rho, sD W, b) else None
  else None.
Definition anaCH2 (F : fam) (s : N) : option lin3s7_child.fstate :=
  match F with FO P tE => anaSH2 P s | FE P tE => anaEH2 P s | _ => None end.
Lemma anaCH2_eq F s : anaCH2 F s = lin3s8_chain.anaC F s.
Proof.
  destruct F as [P []|P []|P|P]; try exact eq_refl; cbn [anaCH2 lin3s8_chain.anaC].
  - unfold anaEH2, lin3s8_chain.anaE. cbv zeta. rewrite !blkY_W2. exact eq_refl.
  - unfold anaSH2, lin3s7_child.anaS. cbv zeta. rewrite !blkY_W2. exact eq_refl.
Qed.
