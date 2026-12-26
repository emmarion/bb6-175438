From BusyCoq Require BB62.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b2_rle lin3b2_sim lin3s4_sim lin3s10_lm lin3s11_tape lin3s11_frame lin3e4_loc.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Definition appLc (c : rcfg) (Y : list run) : rcfg := let '(q, LL, s, RR) := c in (q, LL ++ Y, s, RR).
Definition LLocF (f : mac) : Prop :=
  forall c c' k Y, f c = Some (c', k) -> f (appLc c Y) = Some (appLc c' Y, k).
Definition BLoc (f : mac) : Prop :=
  forall c c' k, f c = Some (c', k) -> forall X Y, LB (denote (appLc (appR c X) Y)) (denote (appLc (appR c' X) Y)) k.
Lemma appLc_appR c X Y : appR (appLc c Y) X = appLc (appR c X) Y.
Proof. destruct c as [[[q LL] s] RR]. reflexivity. Qed.
Theorem bloc_of f : LLocF f -> WLoc f -> BLoc f.
Proof.
  intros HL HW c c' k H X Y. rewrite <- !appLc_appR. exact (HW _ _ _ (HL _ _ _ Y H) X).
Qed.
Definition vappL (v : lmv) (Y : list run) : lmv :=
  LMV (vn v) (vL0 v ++ Y) (vDg v) (vT v) (vR v) (vX v) (vdec v) (vphi v) (vP v) (vmem v).
Definition omapL (Y : list run) (o : option (rcfg * N)) : option (rcfg * N) :=
  match o with Some (c', k) => Some (appLc c' Y, k) | None => None end.
Definition LFun (gv : lmv -> rcfg -> option (rcfg * N)) : Prop :=
  forall v c c2 Y, gv (vappL v Y) c2 = omapL Y (gv v c).
Definition lgood (c : rcfg) : bool :=
  let '(q, LL, s, RR) := c in match LL with [(S0, a)] => negb (N.eqb a 2) | _ => true end.
Lemma left_split_app (LL : list run) n L0 (Y : list run) : match LL with [(S0, a)] => negb (N.eqb a 2) | _ => true end = true ->
  left_split LL = Some (n, L0) -> left_split (LL ++ Y) = Some (n, L0 ++ Y).
Proof.
  intros Hg H. destruct LL as [|[[] a] rest]; try discriminate. cbn [app left_split] in H |- *.
  destruct (N.eqb_spec a 2) as [->|Ha].
  - destruct rest as [|[[] m] L0'].
    + cbn in Hg. discriminate.
    + injection H as <- <-. reflexivity.
    + injection H as <- <-. reflexivity.
  - destruct (2 <? a)%N; [|discriminate]. injection H as <- <-. reflexivity.
Qed.
Lemma mklmvS_appL c v Y : lgood c = true -> mklmvS c = Some v -> mklmvS (appLc c Y) = Some (vappL v Y).
Proof.
  destruct c as [[[q LL] s] RR]. cbn [lgood appLc]. intro Hg. destruct q, s; cbn [mklmvS]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  rewrite (left_split_app _ _ _ Y Hg E1).
  destruct (parse7R RR) as [[[Dg T] [|r1 [|r2 R2]]]|]; try discriminate.
  destruct (strip _ RR) as [R'|]; [|discriminate].
  intro H. injection H as <-. reflexivity.
Qed.
Lemma lgood_appL c Y v : mklmvS c = Some v -> lgood c = true -> lgood (appLc c Y) = true.
Proof.
  destruct c as [[[q LL] s] RR]. cbn [lgood appLc]. intros Hv Hg.
  destruct LL as [|[b a] [|r LL]]; cbn [app]; try exact Hg.
  - destruct q, s; cbn in Hv; discriminate.
  - destruct Y as [|y Y]; [exact Hg|destruct b; reflexivity].
Qed.
Theorem gV_lloc gv guard : LFun gv -> (forall v Y, guard (vappL v Y) = guard v) ->
  LLocF (ifM lgood (gV gv guard)).
Proof.
  intros Hf Hg c c' k Y H. unfold ifM in H |- *. destruct (lgood c) eqn:El; [|discriminate].
  unfold gV in H |- *. destruct (mklmvS c) as [v|] eqn:Ev; [|discriminate].
  rewrite (lgood_appL c Y v Ev El), (mklmvS_appL c v Y El Ev), Hg.
  destruct (guard v); [|discriminate]. rewrite (Hf v c (appLc c Y) Y), H. reflexivity.
Qed.
Theorem gV_bloc gv guard : LFun gv -> (forall v Y, guard (vappL v Y) = guard v) -> WLoc (gV gv guard) ->
  BLoc (ifM lgood (gV gv guard)).
Proof. intros Hf Hg HW. apply bloc_of; [exact (gV_lloc _ _ Hf Hg)|exact (ifM_wloc _ _ HW)]. Qed.
Ltac lfun_tac :=
  intros v c c2 Y; cbn [vappL vn vL0 vDg vT vR vX vdec vphi vP vmem];
  repeat match goal with
         | |- context [match ?x with _ => _ end] =>
           match x with
           | context [vL0 _] => fail 1
           | _ => destruct x
           end
         | |- context [if ?x then _ else _] =>
           match x with
           | context [vL0 _] => fail 1
           | _ => destruct x
           end
         end;
  cbn [omapL].
Lemma death_lfun : LFun try_death3_v.
Proof. unfold try_death3_v, death_quick_v, try_deathK_v. lfun_tac. all: reflexivity. Qed.
Theorem death_bloc : BLoc (ifM lgood (gV try_death3_v deathG)).
Proof. apply gV_bloc; [exact death_lfun|reflexivity|exact death_wloc]. Qed.
