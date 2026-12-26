From L3 Require lin3e280_gap lin3e281_clear lin3e299_loose lin3e41_tow lin3e526_stop lin3e539_unwind lin3e540_cross lin3e545_build lin3e545_layout.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e280_gap lin3e281_clear lin3e526_stop.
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
Local Opaque lin3e190_merge.mass lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Opaque coin lin3e258_forecast.forecast lin3e223_place.bigToken lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast coin.
Local Open Scope nat_scope.
Local Opaque coin lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitValue lin3e271_full.train_cost lin3e229_hit.hitY.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue.
From L3 Require Import lin3e299_loose.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast.
From L3 Require Import lin3e539_unwind lin3e540_cross.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e9_unit.KR.
From L3 Require Import lin3e545_layout lin3e545_build.
Local Open Scope nat_scope.
Lemma stopped_rows f ds s ss r :
 stops f ds s ss r ->
 forall Q x,
 built (S (length ds)) Q (zoneT (f::ds) (s::ss) []) ->
 built (S (length ds)) (S Q) (zoneT (f::ds) (cleared (f::ds) (s::ss) r x) []).
Proof.
 revert f s ss r. induction ds as [|a ds IH];intros f [[[rs G] [g|]] [gf|]] ss r H;
    try contradiction;intros Q x [F B].
 - split;[|exact I]. exact (proj1 (clear_fit _ f r _ _ _ _ _ F)).
 - destruct ss as [|t ss];[destruct H as [_ U];contradiction|].
   destruct H as (_ & E & U).
   pose proof (clear_fit Q f r rs G g gf
     (coin f r (rs,G,Some g,Some gf)) F) as [X Y].
   split;[exact X|]. rewrite Y.
   exact (IH a t ss _ U (Q/4) x B).
Qed.
Lemma contact_rows P ds ss r C x v :
 descend P ds ss r C x v ->
 forall Q y, S Q=4*4^length ds ->
 built (length ds) Q (zoneT ds ss [loose C v]) ->
 built (S (length ds)) (S Q) (refill ds ss r y).
Proof.
 intro V. induction V as [f x v K B H|f ds ss r rs G g gf C x v s U J IH];intros Q y E T.
 - change (S Q=4) in E. rewrite E.
   split;[split;[lia|split;reflexivity]|exact I].
 - destruct T as [F A]. destruct (clear_fit Q f r rs G g gf (coin f r s) F) as [X Y].
   split;[exact X|]. rewrite Y. apply IH;[|exact A].
   cbn [length] in E. rewrite Nat.pow_succ_r in E by lia.
   pose proof (Nat.div_mod (S Q) 4 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (S Q) 4 ltac:(lia)). lia.
Qed.
