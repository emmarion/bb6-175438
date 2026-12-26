From Coq Require Import Lia. Unset Lia Cache. Unset Nia Cache.
(* lin3z09: text and proofs of lin3z04_fin.v over the word map lin3z09_blk.blkY (constant work per letter); same theorems.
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
From L3 Require Import lin3z09_reg.
Set Warnings "-abstract-large-number".
From L3 Require Import lin3e47_fast lin3c6_fast lin3c6_eng lin3z09_blk.
From L3 Require Import lin3z09_h2 lin3z09_kern lin3z09_win.


(* ---------- CHAIN's list step with phiFNH2 (text of lin3s10_core's C copies, phiFNC -> phiFNH; usedWQ bound once) ---------- *)
Definition usedWQH : fam -> N -> N -> N := usedWQY.
Lemma usedWQH_eq Fm s k : usedWQH Fm s k = lin3s5_vdesc.usedWQ Fm s k.
Proof. exact (usedWQY_eq Fm s k). Qed.
Definition jumpFH : nat -> fam -> N -> N -> N := jumpY.
Lemma jumpFH_eq fu Fm s G : jumpFH fu Fm s G = lin3s5_absorb.jumpF fu Fm s G.
Proof. exact (jumpY_eq fu Fm s G). Qed.

Definition canonF3H (X : list lin3r_round.rt) (T : tailT) : option (fam * N * (list nat * tailT)) :=
  match lin3s5_child.rt2dgA X 0 [] with
  | Some Dl =>
    match decodeY Dl T with
    | Some (Fm, sm) =>
      if (famOKb Fm && (sm <=? lin3e0_fastphi.maxSNW Fm)%N)%bool then
        let PS := phiFNH2 Fm sm in
        if (rts_eqb X (enc (fst PS)) && tail_eqb T (snd PS))%bool then Some (Fm, sm, PS) else None
      else None
    | None => None
    end
  | None => None
  end.
Lemma canonF3H_eq X T : canonF3H X T = lin3s5_absorb.canonF3 X T.
Proof.
  unfold canonF3H, lin3s5_absorb.canonF3. destruct (lin3s5_child.rt2dgA X 0 []); [|reflexivity].
  rewrite ?decodeY_eq. destruct (lin3e0_sim7.decodeW _ T) as [[Fm sm]|]; [|reflexivity]. rewrite phiFNH2_eq. reflexivity.
Qed.
Fixpoint canonStrideFH (w fuel : nat) (X : list lin3r_round.rt) (T : tailT) (k : nat) {struct fuel} : option nat :=
  match canonF3H X T with
  | Some _ => Some k
  | None => match fuel with
            | O => None
            | S f => match iterC w X T with Some (Y, T', _) => canonStrideFH w f Y T' (k + w) | None => None end
            end
  end.
Lemma canonStrideFH_eq w fuel : forall X T k, canonStrideFH w fuel X T k = lin3s5_chain.canonStrideF w fuel X T k.
Proof.
  induction fuel as [|f IH]; intros X T k; cbn [canonStrideFH lin3s5_chain.canonStrideF]; rewrite canonF3H_eq;
    [reflexivity|]. destruct (lin3s5_absorb.canonF3 X T); [reflexivity|].
  destruct (iterC w X T) as [[[Y T'] x]|]; [apply IH|reflexivity].
Qed.

Definition cstepChkK3H (fc : nat) (k : N) (Fm : fam) (s : N) (R : list lin3b2_rle.run)
  : option (N * nat * fam * N * list lin3b2_rle.run) :=
  match R with
  | (S0, G) :: R1 =>
    let uq := usedWQH Fm s k in
    let gc := (G - uq)%N in
    if ((k <=? s)%N && (uq <=? G)%N && (gc <=? 64)%N)%bool then
      match lin3m3_chain.wtake R1 [] with
      | Some (w, h, R') =>
        let PS := phiFNH2 Fm (s - k) in
        let cells := tc (snd PS) ++ repeat S0 (N.to_nat gc) ++ w in
        match lin3m3_chain.tokz cells 0 [] with
        | Some (Y, T') =>
          if lin3m3_chain.sym_list_eqb (flat Y ++ tc T') cells then
            match canonStrideFH 1 fc (enc (fst PS) ++ Y) T' 0 with
            | Some k2 =>
              match iterC k2 (enc (fst PS) ++ Y) T' with
              | Some (Z, T'', u) =>
                if (N.of_nat u <=? h)%N then
                  match canonF3H Z T'' with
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
Lemma cstepChkK3H_eq fc k Fm s R : cstepChkK3H fc k Fm s R = lin3s5_chain.cstepChkK3 fc k Fm s R.
Proof.
  unfold cstepChkK3H, lin3s5_chain.cstepChkK3. destruct R as [|[[] G] R1]; try reflexivity. cbv zeta.
  rewrite !usedWQH_eq. destruct (_ && _ && _)%bool; [|reflexivity].
  destruct (lin3m3_chain.wtake R1 []) as [[[w h] R']|]; [|reflexivity]. cbv zeta. rewrite ?outY_eq, phiFNH2_eq.
  destruct (lin3m3_chain.tokz _ 0 []) as [[Y T']|]; [|reflexivity].
  destruct (lin3m3_chain.sym_list_eqb _ _); [|reflexivity]. rewrite canonStrideFH_eq.
  destruct (lin3s5_chain.canonStrideF _ _ _ _ _) as [k2|]; [|reflexivity].
  destruct (iterC k2 _ T') as [[[Z T''] u]|]; [|reflexivity].
  destruct (N.of_nat u <=? h)%N; [|reflexivity]. rewrite canonF3H_eq. reflexivity.
Qed.
Definition cstepStep3GH (fu fc : nat) (Fm : fam) (s : N) (R : list lin3b2_rle.run)
  : option (N * nat * fam * N * list lin3b2_rle.run) :=
  match R with
  | (S0, G) :: R1 => if lin3s4_guard.rshort 64 R1 then cstepChkK3H fc (jumpFH fu Fm s G) Fm s R else None
  | _ => None
  end.
Lemma cstepStep3GH_eq fu fc Fm s R : cstepStep3GH fu fc Fm s R = lin3s9_chain.cstepStep3G fu fc Fm s R.
Proof.
  unfold cstepStep3GH, lin3s9_chain.cstepStep3G, lin3s5_chain.cstepStep3.
  destruct R as [|[[] G] R1]; try reflexivity. destruct (lin3s4_guard.rshort 64 R1); [|reflexivity].
  rewrite cstepChkK3H_eq, jumpFH_eq. reflexivity.
Qed.



(* ---------- the chain loop ---------- *)
Fixpoint chainLoop9H (fu fc fuel : nat) (Fm : fam) (s : N) (f : option lin3s7_child.fstate) (n : N)
  (R : list lin3b2_rle.run) (st : nat) {struct fuel} : fam * N * N * list lin3b2_rle.run * nat :=
  match fuel with
  | O => (Fm, s, n, R, st)
  | S fl =>
    match lin3c4_cdiv.chOD Fm f R with
    | Some (inc, F2, s2, f2, R2) => chainLoop9H fu fc fl F2 s2 (Some f2) (n + inc)%N R2 (S st)
    | None =>
      match cstepStep3GH fu fc Fm s R with
      | Some (inc, _, F2, s2, R2) => chainLoop9H fu fc fl F2 s2 (anaCH2 F2 s2) (n + inc)%N R2 (S st)
      | None => (Fm, s, n, R, st)
      end
    end
  end.
Lemma chainLoop9H_eq fu fc fuel : forall Fm s f n R st,
  chainLoop9H fu fc fuel Fm s f n R st = lin3s9_chain.chainLoop9 fu fc fuel Fm s f n R st.
Proof.
  induction fuel as [|fl IH]; intros Fm s f n R st; [reflexivity|]. cbn [chainLoop9H lin3s9_chain.chainLoop9].
  rewrite lin3c4_cdiv.chOD_eq. destruct (lin3s8_chain.chO Fm f R) as [[[[[inc F2] s2] f2] R2]|]; [apply IH|].
  rewrite cstepStep3GH_eq.
  destruct (lin3s9_chain.cstepStep3G fu fc Fm s R) as [[[[[inc x] F2] s2] R2]|]; [|reflexivity].
  rewrite anaCH2_eq. apply IH.
Qed.
Definition cstepGL (R : list run) : bool :=
  match R with
  | (S0, _) :: R1 => if rshortF 64 R1 then match lin3m3_chain.wtake R1 [] with Some (_, _, _ :: _) => true | _ => false end else false
  | _ => false
  end.
Lemma cstepGL_eq R : cstepGL R = cstepG R.
Proof.
  destruct R as [|[b G] R1]; [reflexivity|]. destruct b; [|reflexivity]. unfold cstepGL, cstepG. generalize (rshortF 64 R1). intro b.
  destruct b; reflexivity.
Qed.
Definition genStepH (F : fam) (s : N) (f : option lin3s7_child.fstate) (n : N) (R : list run) (Z : list titem) : option sst :=
  if len4 R then
    match lin3c4_cdiv.chOD F f R with
    | Some (inc, F2, s2, f2, R2) => Some (F2, s2, Some f2, (n + inc)%N, R2, Z, 1%nat)
    | None =>
      if cstepGL R then
        match cstepStep3GH lin3s5_chain.fuH lin3s5_chain.fuR F s R with
        | Some (inc, _, F2, s2, R2) => Some (F2, s2, anaCH2 F2 s2, (n + inc)%N, R2, Z, 1%nat)
        | None => None
        end
      else None
    end
  else
    match unfold1 Z with
    | Some (rs, Z1) => Some (F, s, f, n, R ++ rs, Z1, 0%nat)
    | None => None
    end.
Lemma genStepH_eq F s f n R Z : genStepH F s f n R Z = genStepW F s f n R Z.
Proof.
  unfold genStepH, genStepW. rewrite cstepGL_eq. destruct (len4 R); [|exact eq_refl].
  destruct (lin3c4_cdiv.chOD F f R) as [[[[[inc F2] s2] f2] R2]|]; [exact eq_refl|].
  destruct (cstepG R); [|exact eq_refl]. rewrite cstepStep3GH_eq.
  destruct (lin3s9_chain.cstepStep3G _ _ F s R) as [[[[[inc x] F2] s2] R2]|]; [|exact eq_refl].
  rewrite anaCH2_eq. exact eq_refl.
Qed.
Definition sstepH (F : fam) (s : N) (f : option lin3s7_child.fstate) (n : N) (R : list run) (Z : list titem) : option sst :=
  match Z, R with
  | TReg p0 M :: Z', [] =>
    match f with
    | Some f0 =>
      let k := Nat.min (M - 1) (p0 - 1) in
      match (if Nat.leb 1 k then trainStepY F f0 p0 k else None) with
      | Some (inc, F2, s2, f2) => Some (F2, s2, Some f2, (n + inc)%N, [], TReg (p0 - k) (M - k) :: Z', 1%nat)
      | None =>
        match unfold1 Z with
        | Some (rs, Z1) => match unfold1 Z1 with Some (rs2, Z2) => Some (F, s, f, n, rs ++ rs2, Z2, 0%nat) | None => None end
        | None => None
        end
      end
    | None => None
    end
  | TReg p0 M :: Z', [(S0, G); (S1, six)] =>
    if ((six =? 6)%N && (G =? 6 * lin3e0_fastphi.LpF (S p0))%N)%bool
    then Some (F, s, f, n, [], TReg (S p0) (S M) :: Z', 0%nat)
    else genStepH F s f n R Z
  | _, _ => genStepH F s f n R Z
  end.
Lemma sstepH_eq F s f n R Z : sstepH F s f n R Z = sstepW F s f n R Z.
Proof.
  assert (ET : forall f0 p k, trainStepW F f0 p k = trainStepY F f0 p k) by (intros; rewrite lin3e47_chain.trainStepW_eq, trainStepY_eq; reflexivity).
  unfold sstepH, sstepW.
  repeat match goal with |- context [genStepH ?a ?b ?c ?d ?e ?g] => rewrite (genStepH_eq a b c d e g) end.
  destruct Z as [|[r|p0 M] Z']; try exact eq_refl. destruct R as [|r R]; [|exact eq_refl]. destruct f as [f0|]; [|exact eq_refl].
  rewrite ET. exact eq_refl.
Qed.
Fixpoint chainLoopSH (fu fc fuel : nat) (F : fam) (s : N) (f : option lin3s7_child.fstate) (n : N) (R : list run) (Z : list titem)
  (st : nat) : fam * N * N * list run * list titem * nat :=
  match fuel with
  | O => (F, s, n, R, Z, st)
  | S fl =>
    match Z with
    | [] => let '(F', s', n', R', st') := chainLoop9H fu fc fl F s f n R st in (F', s', n', R', [], st')
    | _ =>
      match sstepH F s f n R Z with
      | Some (F2, s2, f2, n2, R2, Z2, d) => chainLoopSH fu fc fl F2 s2 f2 n2 R2 Z2 (d + st)
      | None => (F, s, n, R, Z, st)
      end
    end
  end.
Lemma chainLoopSH_eq fu fc fuel : forall F s f n R Z st,
  chainLoopSH fu fc fuel F s f n R Z st = chainLoopSW fu fc fuel F s f n R Z st.
Proof.
  induction fuel as [|fl IH]; intros F s f n R Z st; [exact eq_refl|]. cbn [chainLoopSH chainLoopSW].
  rewrite sstepH_eq. destruct Z as [|z Z'].
  - rewrite chainLoop9H_eq. exact eq_refl.
  - destruct (sstepW F s f n R (z :: Z')) as [[[[[[[F2 s2] f2] n2] R2] Z2] d]|]; [apply IH|exact eq_refl].
Qed.
Definition chainSvH2 (v : lmv) : smac := fun sc =>
  let '(c, Z) := sc in
    if (rshortF 64 (vR v) && tail_eqb (vT v) tE)%bool then
    match vdec v with
    | Some (Fm, sm) =>
      if (famOKb Fm && (sm <=? lin3e0_fastphi.maxSNW Fm)%N &&
          list_nat_eqb (vDg v) (fst (phiv (vphi v) Fm sm)) && tail_eqb (vT v) (snd (phiv (vphi v) Fm sm)))%bool then
        match chainLoopSH lin3s5_chain.fuH lin3s5_chain.fuR lin3s5_chain.fuK Fm sm (anaCH2 Fm sm) (vn v) (vR v) Z 0 with
        | (F', s', n', R', Z', O) => None
        | (F', s', n', R', Z', S _) =>
          let PS := phiFNH2 F' s' in Some ((outY (vL0 v) n' (fst PS) (snd PS) R', Z'), 0%N)
        end
      else None
    | None => None
    end
    else None.
Lemma chainSvH2_eq v sc : chainSvH2 v sc = chainSvW v sc.
Proof.
  destruct sc as [c Z]. unfold chainSvH2, chainSvW. destruct (_ && _)%bool; [|exact eq_refl].
  destruct (vdec v) as [[Fm sm]|]; [|exact eq_refl]. destruct (_ && _ && _ && _)%bool; [|exact eq_refl].
  rewrite chainLoopSH_eq, anaCH2_eq.
  destruct (chainLoopSW _ _ _ Fm sm _ (vn v) (vR v) Z 0) as [[[[[F' s'] n'] R'] Z'] [|st]]; [exact eq_refl|].
  cbv zeta. rewrite ?outY_eq, phiFNH2_eq. exact eq_refl.
Qed.
Definition e407H2 : lsmac := fo (liftSLvW2 chainSvH2).
Lemma e407H2_eq x : e407H2 x = ent 64 407 x.
Proof.
  change (ent 64 407 x) with (fo chainT x). unfold e407H2. apply fo_ext. unfold chainT. apply liftSLvW2_eq.
  intros v sc. rewrite chainSvH2_eq. apply chainSvW_eq.
Qed.
Lemma e407H2_sound : LSound e407H2.
Proof. intros x y k H. rewrite e407H2_eq in H. exact (proj1 (ent_FM 64 407) _ _ _ H). Qed.
