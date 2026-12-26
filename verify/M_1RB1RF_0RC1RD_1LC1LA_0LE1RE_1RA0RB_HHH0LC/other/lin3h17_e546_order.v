From L3 Require lin3e27_geo lin3e38_k2 lin3e504_age lin3e504_band lin3h15_base lin3h15_e504_band lin3h15_e504_hist lin3h15_e504_train.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Local Open Scope Z_scope.
Local Opaque lin3e237_value.price3 lin3e257_div.token lin3r13_psi.psi lin3e93_sweep.p4.
Local Open Scope nat_scope.
Local Opaque lin3e190_merge.mass lin3e230_cost.thirdGap lin3e366_drop.nextD lin3e366_drop.billD.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast lin3e223_place.bigToken lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR lin3e504_hist.due lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast.
From L3 Require Import lin3e27_geo.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitValue lin3e229_hit.hitY.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitY lin3e229_hit.hitValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e9_unit.KR.
From L3 Require Import lin3e38_k2 lin3e504_age lin3e504_band.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque kap2K c2K.
From L3 Require Import lin3h15_base lin3h15_e504_hist lin3h15_e504_band lin3h15_e504_train.
Local Opaque due.
Section Line.
Context {LINE_ : Line}.
Local Notation due_step := (@lin3h15_e504_hist.due_step LINE_).
Local Notation due_band := (@lin3h15_e504_band.due_band LINE_).
Local Notation adjacent := (@lin3h15_e504_train.adjacent LINE_).
Lemma due_floor ka Q : (6<=ka)%nat ->
 due ka 0<=due ka Q /\ 0<=vL lam2 (kap2K ka) (due ka Q).
Proof.
 intro K. induction Q as [|Q [H J]].
 - pose proof (due_band ka 0 K ltac:(lia)) as (_ & _ & V). split;[lia|exact V].
 - rewrite due_step by assumption. unfold vL,lam2 in *. lia.
Qed.
Lemma older_floor ka Q j : (6<=ka)%nat ->
 due ka 0<=old ka Q j /\ 0<=vL lam2 (kap2K ka) (old ka Q j).
Proof.
 intro K. unfold old. destruct (due_floor ka (Q-S j) K) as [X Y].
 pose proof (proj1 (two_rates j)) as D.
 assert (M:vL lam2 (kap2K ka) (due ka (Q-S j))<=
     vL lam2 (kap2K ka) (aged ka j (due ka (Q-S j)))).
 { rewrite aged_mass,<-Z.mul_1_l at 1. apply Z.mul_le_mono_nonneg_r;assumption. }
 unfold vL,lam2 in *. lia.
Qed.
Lemma older_index ka Q j m :
 (6<=ka)%nat -> (j<=m<Q)%nat -> old ka Q j<=old ka Q m.
Proof.
 intros K [L H]. induction L as [|m L IH];[lia|].
 pose proof (adjacent ka Q m K H) as E.
 pose proof (proj2 (older_floor ka Q m K)).
 specialize (IH ltac:(lia)). unfold vL,muL,lam2 in *. lia.
Qed.
Lemma later_index ka Q j :
 (6<=ka)%nat -> (j<Q)%nat -> old ka Q j<=old ka (S Q) j.
Proof.
 intros K H. unfold old.
 assert (L:vL lam2 (kap2K ka) (due ka (Q-S j))<=vL lam2 (kap2K ka) (due ka (S Q-S j))).
 { replace (S Q-S j)%nat with (S (Q-S j)) by lia.
   rewrite due_step by exact K. pose proof (proj2 (due_floor ka (Q-S j) K)).
   unfold vL,lam2 in *. lia. }
 pose proof (Z.mul_le_mono_nonneg_l _ _ (muL lam2^Z.of_nat j)
   ltac:(pose proof (proj1 (two_rates j));lia) L) as E.
 rewrite <-!aged_mass in E. unfold vL,lam2 in E. lia.
Qed.
End Line.
