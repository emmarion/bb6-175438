From L3 Require lin3e281_clear lin3e34_tr lin3e38_up lin3e41_cyc lin3e41_tow lin3e525_tick lin3e545_layout.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr lin3e38_up lin3e41_tow lin3e281_clear.
Local Open Scope nat_scope.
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
Local Opaque lin3e190_merge.mass lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Opaque lin3e280_gap.coin lin3e258_forecast.forecast lin3e223_place.bigToken lin3e257_gate.outR.
From L3 Require Import lin3e525_tick.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast lin3e280_gap.coin.
Local Open Scope nat_scope.
Local Opaque lin3e280_gap.coin lin3e258_forecast.forecast.
From L3 Require Import lin3e41_cyc.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitValue lin3e271_full.train_cost lin3e229_hit.hitY.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e9_unit.KR.
From L3 Require Import lin3e545_layout.
Local Open Scope nat_scope.
Theorem regular_rows P r z w : Rise P r z w ->
 forall d A, built d A z -> built d (S A) w.
Proof.
 intro V. induction V as [P r K L H|f r rs G b z U F|f r rs g z U F M|
   f r rs g gf z w U F M J A IH];intros [|d] Q T;try exact I;try contradiction.
 - destruct T as [B C].
   destruct (fit_place Q _ (lvOf (dP f) (plS (dP f) r rs G b)) B)
     as [X E].
   + destruct b;[right|left];reflexivity.
   + destruct b;reflexivity.
   + unfold plS. rewrite !marker_length,more. reflexivity.
   + split;[exact X|rewrite E;exact C].
 - destruct T as [B C].
   destruct (fit_drop Q _ (lvOf (dP f) (mgS (dP f) r rs g)) B)
     as (X & E & _).
   + left. reflexivity.
   + reflexivity.
   + unfold mgS. rewrite !marker_length,same. reflexivity.
   + split;[exact X|rewrite (E eq_refl);exact C].
 - destruct T as [B C].
   destruct (fit_drop Q _ (lvOf (dP f) (afterCarry (dP f) r rs g)) B)
     as (X & _ & E).
   + right. reflexivity.
   + reflexivity.
   + unfold afterCarry. rewrite !marker_length,same. reflexivity.
   + split;[exact X|rewrite (E eq_refl);exact (IH _ _ C)].
Qed.
Lemma clear_fit Q f r rs G g gf x :
 let s:lst:=(rs,G,Some g,Some gf) in
 fitsRow Q (lvOf (dP f) s) ->
 fitsRow (S Q) (lvOf (dP f) (empty_row f r s x)) /\ S Q/4=S (Q/4).
Proof.
 intros s F. destruct (fit_drop Q _ (lvOf (dP f) (empty_row f r s x)) F)
    as (X & _ & E).
 - right. reflexivity.
 - reflexivity.
 - unfold s,empty_row. cbn [rsOf fst]. rewrite !marker_length,same. reflexivity.
 - exact (conj X (E eq_refl)).
Qed.
