From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e263_rule lin3e259_block lin3e263_period lin3e264_height lin3e264_layout lin3e255_depth lin3e277_rows lin3e277_live.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma stop_full d ds e mode Q r top :
 stop_checks (d::ds) mode Q r top -> extra (d::ds) e mode Q=[e].
Proof.
 revert d mode Q r. induction ds as [|f t IH];intros d mode Q r [F [_ S0]];
 cbn [extra];rewrite F;[reflexivity|exact (IH f _ _ _ S0)].
Qed.
Definition cycle_length m := 4^(S (S m)).
Definition cycle_depth m := 3+2*(S (S m)).
Theorem stop_date ka d f p A b Q top :
 16*b<=Q -> stop_turn ka d f p A b Q top ->
 Q+1=16*b+cycle_length (extraCount b Q).
Proof.
 intros L T. pose proof (stop_full d (f::map p (seq 0 (extraCount b Q))) d
     (established A 1 b) Q (currentR ka A Q) top T) as E.
 apply (proj1 (growth_period _ _ _ _ _ _ _ L)) in E.
 change (Nat.divide (4^length (layout d f p b Q)) (Q-16*b+1)) in E.
 rewrite layout_length,height_div in E.
 pose proof (proj1 (height_band (Q-16*b))) as U.
 unfold cycle_length,extraCount.
 replace (S (S (height (Q-16*b)-2))) with (height (Q-16*b)) by lia. lia.
Qed.
Lemma period_turns m : turns (cycle_depth m)=cycle_length m.
Proof.
 unfold turns,cycle_length,cycle_depth. rewrite four_pow.
 replace (3+2*S (S m)-3) with (2*S (S m)) by lia. reflexivity.
Qed.
