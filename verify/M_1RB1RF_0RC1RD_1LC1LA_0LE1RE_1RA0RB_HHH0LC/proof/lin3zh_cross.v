(* How a register moves in its gap and crosses one marker. The rules serve
   registers ending in tE and in t1, with any of the three heads. The
   evaluated start (lin3zh_train) and the general fall (one_fall) use them. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List ZArith Lia.
From L3 Require Import b2_to_s3_walk d25_to_s5_absorb r2_to_r6_sym r_to_t_count e0_to_e0_fastphi e22_aend_to_aend e9_to_e16_pi.
From L3 Require Import lin3e17_word.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e22_climb lin3r20_jumpc lin3e9_unit lin3s7_cells
 lin3r13_psi lin3c3_marker lin3r20_round lin3r19_jump.
Local Open Scope N_scope.
Definition tail (T : tailT) : Prop := T = tE \/ T = t1.
(* A register with any of its three heads. The head digit 0 stands one bank above the digit 1, and has one cell less. *)
Definition headH (h : option bool) : list nat := match h with None => [] | Some b => [hdd b] end.
Definition regH (h : option bool) (w : list ps) : list rt := enc ((2 :: headH h) ++ dg w ++ [0])%nat.
Definition headBank (h : option bool) (P : nat) : Z := match h with Some true => 4 ^ Z.of_nat (S P) | _ => 0 end.
Definition headCell (h : option bool) : N := match h with Some false => 1 | _ => 0 end.
Lemma headH_le h : Forall (fun x => (x <= 1)%nat) (headH h).
Proof. destruct h as [[]|]; repeat constructor. Qed.
(* A register goes on in its gap to a later word. Its value less the gap stays the same, and so do the cells. *)
Theorem jump_word T h h' w X (G G' : N) : tail T -> (h = None <-> h' = None) -> okG w -> okG X -> length X = length w ->
  (Ew X + headBank h' (length w) - Z.of_N G' = Ew w + headBank h (length w) - Z.of_N G)%Z ->
  G' < G \/ h = Some true /\ h' = Some false ->
  exists d, N.of_nat d + cellsW X + headCell h' + G' = cellsW w + headCell h + G /\
  forall l n r, cfgR l n (regH h w) (tc T *> [S0]^^(N.to_nat G) *> r) -[tm]->* cfgR l (d + n) (regH h' X) (tc T *> [S0]^^(N.to_nat G') *> r).
Proof.
  intros HT Par Ow OX L E Down. set (P := length w) in *.
  set (F := match h with None => FE P T | Some _ => FO P T end). set (low := fun h => match h with Some false => true | _ => false end).
  assert (HF : F = FO P T \/ F = FE P T) by (unfold F; destruct h; auto).
  assert (OF : famOK F) by (destruct HF as [-> | ->]; exact HT).
  destruct (okG_blk w Ow) as (Fw & Bw & Kw). destruct (okG_blk X OX) as (FX & BX & KX). rewrite L in BX, KX. fold P in Bw, Kw.
  pose proof (vOf_max F P T (low h) _ HF Bw) as Mw. pose proof (vOf_max F P T (low h') _ HF BX) as MX.
  pose proof (block_digits F P T (low h) _ HF Bw) as Pw. pose proof (block_digits F P T (low h') _ HF BX) as PX.
  pose proof (block_cells F P T (low h) _ HF Bw) as Cw. pose proof (block_cells F P T (low h') _ HF BX) as CX.
  rewrite Kw in Pw, Cw. rewrite KX in PX, CX.
  assert (Hw : preD F (low h) = (2 :: headH h)%nat) by (unfold F; destruct h as [[]|]; reflexivity).
  assert (HX : preD F (low h') = (2 :: headH h')%nat).
  { unfold F. destruct h as [b|], h' as [[]|]; try reflexivity; [discriminate (proj2 Par eq_refl)|discriminate (proj1 Par eq_refl)..]. }
  rewrite Hw in Pw, Cw. rewrite HX in PX, CX.
  set (i := vOf F (low h) (LpN P) (idx w)) in *. set (j := vOf F (low h') (LpN P) (idx X)) in *.
  pose proof (idx3 w Fw) as Iw. pose proof (idx3 X FX) as IX. rewrite L in IX. fold P in Iw.
  pose proof (f_equal Z.of_N (lin3e0_fastphi.LpN_q P)) as Q. rewrite N2Z.inj_add, !N2Z.inj_mul, N2Z.inj_pow, nat_N_Z in Q.
  assert (V : (psi F j - Z.of_N G' = psi F i - Z.of_N G)%Z /\ (j <= i \/ G' < G) /\
    (3 * Z.of_N i - 3 * Z.of_N j = Ew w + Z.of_N (cellsW w) + headBank h P + Z.of_N (headCell h) - Ew X - Z.of_N (cellsW X) - headBank h' P - Z.of_N (headCell h'))%Z).
  { unfold psi. unfold i, j, F in *. clear HF OF Pw PX Hw HX Mw MX Ow OX Fw FX Kw KX HT. destruct h as [[]|], h' as [[]|]; try (exfalso; clear - Par; destruct Par; intuition discriminate);
      cbn [vOf sOf low headH headBank headCell hdd lin3s5_child.cellsD] in *; unfold sOf in *; clear Par;
      (split; [|split; [destruct Down as [D|[D1 D2]]; [right; exact D|try discriminate; left]|]]); lia. }
  destruct V as (V & Ord & Cells).
  assert (Le : j <= i).
  { destruct Ord as [O|O]; [exact O|]. destruct (N.le_gt_cases j i) as [A|A]; [exact A|exfalso].
    pose proof (psi_mono F j (j - i) OF MX ltac:(lia)) as M. replace (j - (j - i)) with i in M by lia. lia. }
  pose proof (used_psi F i (i - j) OF Mw ltac:(lia)) as U. replace (i - (i - j)) with j in U by lia.
  exists (3 * N.to_nat (i - j))%nat. split; [lia|]. intros l n r.
  pose proof (phi_jump_N F i (i - j) G l n r OF Mw ltac:(lia) ltac:(lia)) as J. replace (i - (i - j)) with j in J by lia.
  replace (G - usedFN F i (i - j)) with G' in J by lia. rewrite Pw, PX in J. exact J.
Qed.
(* The digits that a register takes at a marker when its word fits: tE adds the digit Dp, t1 uses four blanks more and carries. *)
Definition landed (T : tailT) (v : list ps) : list ps := match T with tE => v ++ [pDp] | _ => exitW v end.
(* One marker behind the gap G. If the price of the register is the value of a word v that fits, it lands on v and goes on with one digit more. *)
Theorem cross_marker T h h' w v (G H : N) : tail T -> (h = None <-> h' = None) -> okG w -> length v = length w -> (1 <= length w)%nat -> NF v -> okW v ->
  3 <= G -> 4 * N.of_nat (tlen T) <= H ->
  (Z.of_N (Tv v) + headBank h' (length w) = Ew w + headBank h (length w) + 2 - Z.of_N G)%Z ->
  let W := landed T v in
  okG W /\ length W = S (length w) /\ Ew W = (4 * Z.of_N (Tv v) - 4 - 4 * Z.of_nat (tlen T))%Z /\
  exists d, N.of_nat d + cellsW W + headCell h' = cellsW w + headCell h + G + 4 * N.of_nat (tlen T) /\
  forall l n r, cfgR l n (regH h w) (tc T *> [S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat H) *> r) -[tm]->*
    cfgR l (d + n) (regH h' W) (tc T *> [S0]^^(N.to_nat (H - 4 * N.of_nat (tlen T))) *> r).
Proof.
  intros HT Par Ow L L2 Nv Ok G3 HH E W. pose proof (Ew_plain v Nv) as V.
  assert (Ne : v <> []) by (intros ->; cbn [length] in L; lia).
  destruct (jump_word T h h' w v G 2 HT Par Ow (okW_okG _ Ok) L ltac:(rewrite V; lia) ltac:(left; lia)) as (d & C & J).
  unfold W, landed. destruct HT as [-> | ->]; cbn [tlen tc length] in *.
  - split; [apply okW_okG, (snoc_ok v pDp Ok Nv); auto|]. split; [rewrite length_app, L; cbn [length]; lia|].
    split; [rewrite (Ew_free v [pDp] Nv); change (Ew [pDp]) with (-4)%Z; change (Z.of_nat (length [pDp])) with 1%Z; lia|].
    exists d. split; [rewrite cellsW_app; cbn [cellsW ccl]; lia|]. intros l n r. rewrite N.sub_0_r.
    eapply evstep_trans; [exact (J l n _)|]. rewrite (mark_ident _ tE 2 (dt 2 ++ [T0]) tE _ _ _ eq_refl).
    unfold regH. change (dt 2 ++ [T0]) with (enc [2%nat;0%nat]). rewrite <- enc_app, dg_app, <- !app_assoc. apply evstep_refl.
  - destruct (exit_ok v Nv Ok ltac:(lia)) as (K' & L' & V' & C'). split; [exact K'|]. split; [lia|]. split; [lia|].
    exists (3 + d)%nat. split; [lia|]. intros l n r. eapply evstep_trans; [exact (J l n _)|]. rewrite (lpow_split 4 H) by exact HH.
    apply progress_evstep. unfold regH, exitW. pose proof (last_split v Ne) as S1. rewrite S1 at 1. rewrite S1 in Nv. apply NF_app in Nv as [Nu Ny].
    apply (wcontact (headH h') (removelast v ++ [lastP v]) l (d + n) _ (headH_le h')
      (NF_noBp _ (proj2 (NF_app _ _) (conj Nu Ny))) (removelast v ++ [pinc (lastP v); pB]) false true).
    rewrite <- app_assoc. apply (rndc_NF_nc _ Nu). apply Forall_inv in Ny. destruct (lastP v); try discriminate; reflexivity.
Qed.
