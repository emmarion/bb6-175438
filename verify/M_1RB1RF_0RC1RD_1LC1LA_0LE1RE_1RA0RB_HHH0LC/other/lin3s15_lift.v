From L3 Require lin3e1b_sim9 lin3s5_child lin3s9_child lin3s9_flev lin3s9_tok.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3b2_sim lin3b2_shift lin3s4_sim lin3s10_lm lin3s11_tape lin3s11_frame lin3s13_fdacc lin3s14_ltape lin3s14_fdesc lin3s14_ffast lin3s14_lmove lin3s14_fb lin3s14_rfdesc lin3s14_rmac2 lin3s15_child.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition LocalLV (g : lmv -> rcfg -> option (rcfg * N)) : Prop :=
  forall v c c2 X, g (setL0 v (vL0 v ++ X)) c2 = option_map (appLk X) (g v c).
Definition liftLR (g : lmv -> rcfg -> option (rcfg * N)) (guard : lmv -> bool) : lsmac :=
  fun x => match x with
  | ((c, Z), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmvS c with
      | Some v => if guard v then match g v c with Some (c', k) => Some (((c', Z), ZL), k) | None => None end else None
      | None => None
      end
    else None
  end.
Theorem liftLR_sound g guard (m : mac) : MSound m -> (forall c v, mklmv c = Some v -> g v c = m c) ->
  LocalV g guard -> LocalLV g -> LSound (liftLR g guard).
Proof.
  intros Hm Heq HR HL [[c Z] ZL] [[c' Z'] ZL'] k. destruct c as [[[q LL] s] RR]. cbn [liftLR].
  destruct (len2 LL) eqn:H2; [|discriminate].
  destruct (mklmvS (q, LL, s, RR)) as [v|] eqn:E; [|discriminate].
  destruct (guard v) eqn:Eg; [|discriminate].
  destruct (g v (q, LL, s, RR)) as [[c1 k1]|] eqn:Ev; [|discriminate].
  intro H. injection H as <- <- <- <-.
  destruct (mklmvS_spec _ _ E) as [_ HX].
  pose proof (HR v _ (appR (q, LL, s, RR) (matI Z)) c1 k1 (matI Z) Eg Ev) as E1.
  pose proof (HL (vapp v (matI Z)) (appR (q, LL, s, RR) (matI Z)) (appL (appR (q, LL, s, RR) (matI Z)) (matL ZL))
                 (matL ZL)) as E2.
  rewrite E1 in E2. cbn [option_map appLk fst snd] in E2.
  pose proof (mklmv_appL q LL s (RR ++ matI Z) (vapp v (matI Z)) (matL ZL) (HX (matI Z)) H2) as E3.
  rewrite (Heq (appL (appR (q, LL, s, RR) (matI Z)) (matL ZL)) _ E3) in E2.
  pose proof (Hm _ _ _ E2) as R.
  cbn [sdenL]. unfold sden. rewrite <- !appL_appR. exact R.
Qed.
Definition childLR : lsmac := liftLR (try_child16F_v lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC) childG.
Theorem childLR_sound : LSound childLR.
Proof.
  apply (liftLR_sound _ _ lin3s9_child.try_child10).
  - exact lin3s9_child.try_child10_sound.
  - intros c v H. rewrite try_child16F_v_eq. exact (try_child10F_v_eq _ _ _ c v H).
  - intros v c c2 c' k X Hg H. rewrite try_child16F_v_eq in *. exact (child10_local v c c2 c' k X Hg H).
  - intros v c c2 X. apply child16_appL.
Qed.
Definition m9LR : lsmac := liftLR at_lm9_v atG.
Theorem m9LR_sound : LSound m9LR.
Proof.
  apply (liftLR_sound _ _ lin3e1b_sim9.at_lm9).
  - exact lin3e1b_sim9.at_lm9_sound.
  - intros c v H. exact (at_lm9_v_eq c v H).
  - intros v c c2 c' k X Hg H. rewrite (at_lm9_appR v c c2 X Hg), H. reflexivity.
  - intros v c c2 X. apply at_lm9_appL.
Qed.
Definition fb2 (c : rcfg) : option (rcfg * N) :=
  let '(q, LL, s, RR) := c in
  if (hasNZ LL && rlen 2 RR && hasNZ RR)%bool then
    if is_wc c then macro c else
    match (if (hasNZ (snd (takeP Pwin LL)) && shiftOK c)%bool then shift c else None) with
    | Some r => Some r
    | None => macro c
    end
  else None.
Theorem fb2_sound c c' k X Y : fb2 c = Some (c', k) ->
  LB (denote (appR (appL c X) Y)) (denote (appR (appL c' X) Y)) k.
Proof.
  destruct c as [[[q LL] s] RR]. unfold fb2.
  destruct (hasNZ LL && rlen 2 RR && hasNZ RR)%bool eqn:HG; [|discriminate].
  apply andb_prop in HG as [HG HNR]. apply andb_prop in HG as [HNL _].
  assert (HM : macro (q, LL, s, RR) = Some (c', k) ->
               LB (denote (appR (appL (q, LL, s, RR) X) Y)) (denote (appR (appL c' X) Y)) k).
  { intro E. exists (N.to_nat k). split; [lia|]. apply macro_sound. cbn [appL appR].
    rewrite (macro_appR q (LL ++ X) s RR Y HNR), (macro_appL _ _ _ _ X _ _ HNL E). reflexivity. }
  destruct (is_wc (q, LL, s, RR)); [exact HM|].
  destruct (hasNZ (snd (takeP Pwin LL)) && shiftOK (q, LL, s, RR))%bool eqn:HT; [|exact HM].
  apply andb_prop in HT as [HT HS].
  destruct (shift (q, LL, s, RR)) as [[c1 k1]|] eqn:ES; [|exact HM].
  intro H. injection H as <- <-. exists (N.to_nat k1). split; [lia|]. apply shift_sound. cbn [appL appR].
  assert (HS2 : shiftOK (q, LL ++ X, s, RR) = true) by exact HS.
  rewrite (shift_appR q (LL ++ X) s RR Y HS2), (shift_appL _ _ _ _ X _ _ HT ES). reflexivity.
Qed.
Definition fbLR : lsmac := fun x => match x with
  | ((c, Z), ZL) => match fb2 c with Some (c', k) => Some (((c', Z), ZL), k) | None => None end
  end.
Theorem fbLR_sound : LSound fbLR.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. cbn [fbLR]. destruct (fb2 c) as [[c1 k1]|] eqn:E; [|discriminate].
  intro H. injection H as <- <- <- <-. cbn [sdenL]. unfold sden.
  exact (fb2_sound _ _ _ _ _ E).
Qed.
Lemma matL_app ZL1 : forall ZL2, matL (ZL1 ++ ZL2) = matL ZL1 ++ matL ZL2.
Proof.
  induction ZL1 as [|[l|a m] ZL1 IH]; intro ZL2; [reflexivity| |]; cbn [app matL]; rewrite IH, app_assoc; reflexivity.
Qed.
Lemma fdesc12_appL v c c2 X :
  try_fdesc12_vA (setL0 v (vL0 v ++ X)) c2 = option_map (appLk X) (try_fdesc12_vA v c).
Proof.
  unfold try_fdesc12_vA, fdesc_out12_vA, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  destruct (_ || _)%bool; [|reflexivity].
  destruct (vR v) as [|[[] G] Rt].
  - destruct (vdec v) as [[[P T'|q Tq|P|P] s]|]; try reflexivity.
    destruct (_ && _ && _)%bool; [|reflexivity].
    destruct (fdescA _ _ _ _ _ _ _ _) as [[[[q' s'] n'] A'] acc'].
    destruct (Nat.ltb q' q); [|reflexivity]. cbn [option_map appLk fst snd].
    rewrite app_assoc. reflexivity.
  - destruct (vdec v) as [[[P T'|q Tq|P|P] s]|]; try reflexivity.
    destruct (_ && _ && _)%bool; [|reflexivity].
    destruct (fdescA _ _ _ _ _ _ _ _) as [[[[q' s'] n'] A'] acc'].
    destruct (Nat.ltb q' q); [|reflexivity]. cbn [option_map appLk fst snd].
    rewrite app_assoc. reflexivity.
  - reflexivity.
Qed.
Definition fdescLR (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, Z), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmvS c with
      | Some v => if len3 v then match try_fdescF v c with Some (c1, ZL1) => Some (((c1, Z), ZL1 ++ ZL), 0%N) | None => None end
                  else None
      | None => None
      end
    else None
  end.
Theorem fdescLR_sound : LSound fdescLR.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. destruct c as [[[q LL] s] RR]. cbn [fdescLR].
  destruct (len2 LL) eqn:H2; [|discriminate].
  destruct (mklmvS (q, LL, s, RR)) as [v|] eqn:Ev; [|discriminate]. destruct (len3 v) eqn:Hg; [|discriminate].
  destruct (try_fdescF v (q, LL, s, RR)) as [[c1 ZL1]|] eqn:E; [|discriminate]. intro H. injection H as <- <- <- <-.
  destruct (mklmvS_spec _ _ Ev) as [_ HX].
  set (Y := matI Z). set (X := matL ZL).
  pose proof (fdescF_rlocal v _ (appR (q, LL, s, RR) Y) c1 ZL1 Y Hg E) as E2.
  rewrite try_fdescF_eq in E2. apply try_fdescS_spec in E2.
  pose proof (fdesc12_appL (vapp v Y) (appR (q, LL, s, RR) Y) (appL (appR (q, LL, s, RR) Y) X) X) as E3.
  rewrite E2 in E3. cbn [option_map appLk fst snd] in E3.
  pose proof (mklmv_appL q LL s (RR ++ Y) (vapp v Y) X (HX Y) H2) as E4.
  rewrite try_fdesc12_vA_eq, (try_fdesc12_v_eq (appL (appR (q, LL, s, RR) Y) X) _ E4), lin3s9_flev.try_fdesc12_eq in E3.
  pose proof (lin3s9_tok.try_fdesc10_sound _ _ _ E3) as R.
  cbn [sdenL]. unfold sden. fold Y. rewrite matL_app. fold X. rewrite <- appL_app, <- !appL_appR.
  exact R.
Qed.
