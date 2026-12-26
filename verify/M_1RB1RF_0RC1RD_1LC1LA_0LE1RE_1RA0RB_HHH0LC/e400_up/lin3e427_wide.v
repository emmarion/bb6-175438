From L3 Require lin3e20_zone lin3e213_train lin3e233_train lin3e257_forget lin3e257_jump lin3e277_rows lin3e279_rows lin3e281_clear lin3e366_train lin3e391_range lin3e391_top lin3e412_range lin3e412_six lin3e41_tow lin3e426_rows lin3e42_fast lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e213_train.
Import ListNotations.
From L3 Require Import lin3e257_jump lin3e391_range lin3e279_rows lin3e281_clear lin3e257_forget lin3e412_range lin3e391_top lin3e20_zone lin3e277_rows lin3e412_six lin3e426_rows lin3e366_train lin3e233_train lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma empty_amount prev v :
 empty_top prev v=cleared (markers prev) (N.to_nat v).
Proof. rewrite <-(N2Nat.id v) at 1. apply marked_reset. Qed.
Lemma far_bare ds h v R P :
 child_size ds=S (Pnx P) -> installed_bare ds h v R ->
 let e:=bare_size ds h-2 in Pnx P<=e /\ (p4 (S e)<=Z.of_N v)%Z.
Proof.
 intros E (_ & _ & Price) e.
 assert (M:Pnx P+2<=bare_size ds h) by (unfold bare_size,sizeD,z3;rewrite E;lia).
 split;[unfold e;lia|].
 replace (bare_size ds h) with (S (S e)) in Price by (unfold e;lia).
 rewrite fourS in Price. lia.
Qed.
Definition past_short d h v :=
 let P:=dP d in (p4 (S h)<=2*gap_at P v)%Z /\ forall x, ~lin3e277_rows.last_test d x v.
Lemma cleared_wide d r prev v e :
 let top:=empty_top prev v in let out:=snd (jumpR d r top 3) in
 LvD d -> RegA (dP d) -> Pnx (dP d)<=e -> (p4 (S e)<=Z.of_N v)%Z ->
 top_budget d r top 4 -> past_short d e out.
Proof.
 intros top out L A B Min T.
 unfold out,top in *. rewrite empty_amount in T |- *.
 pose proof (ample_gap d e r (markers prev) (N.to_nat v) L A B ltac:(lia) T) as H.
 split;[exact H|intro x;exact (excludes_short d e x _ B H)].
Qed.
Local Opaque lin3e283_scheme.scheduled lin3e283_scheme.rows_at lin3e390_depth.outputB TInv lin3e227_relay.balanceAt jumpR past_short.
