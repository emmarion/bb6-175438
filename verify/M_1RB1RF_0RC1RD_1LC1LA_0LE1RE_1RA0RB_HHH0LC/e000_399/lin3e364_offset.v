From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3e35_kap lin3e36_res lin3e196_balance lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e196_short lin3e196_born lin3e205_collision lin3e205_fall lin3e205_arrival lin3e205_pair lin3e208_gaps lin3e89_arr lin3e197_turn lin3e213_train lin3e89_climb lin3e360_pair lin3e360_gap lin3e360_lower lin3e205_turn lin3e364_cost lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma offset_exact ka i c :
 (3<=ka)%nat -> (S i<=i0K ka)%nat -> birth_cost (P0K ka) c ->
 let p:=P0K ka in
 offsetE ka i c= -strength ka i-14-2*p4 (S p)-8*Z.of_nat (Lp (p-1)).
Proof.
 intros H J F p. assert (C:(c<=4)%nat) by (rewrite (initial_charge _ _ H F);lia).
 set (u:=Z.to_nat (startCost ka)).
 assert (A:(Z.of_nat u=startCost ka)%Z).
 { unfold u,startCost. pose proof (four_pos (S (S (PbK ka)))). lia. }
 assert (B:(p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z).
 { rewrite A. unfold startCost,PbK. rewrite !base_scale. pose proof (four_pos (S (P0K ka))). lia. }
 pose proof (before_train _ _ _ _ H J C B) as G.
 pose proof (proj2 (turn ka i u 0inf 0inf H ltac:(lia) (proj1 B))) as L.
 pose proof (four_pos (S (P0K ka))).
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (proj1 (old_word p ltac:(unfold p;lia))) as D.
 unfold p in D. rewrite kap_kapG,(kap3_P0K ka H) in D.
 unfold offsetE. fold u. unfold gap4,lin3e205_fall.spent,gdead,g3,lin3e205_turn.slack in G,L |- *.
 rewrite (initial_cost ka i H) in G,L |- *. rewrite (initial_charge _ _ H F) in G |- *.
 unfold p,pZ in *. lia.
Qed.
Lemma residual ka i a :
 (3<=ka)%nat ->
 arriveV ka i+p4 (S (baseE ka))-bA15 ka a/15=
 32*p4 (P0K ka)*(KzK ka a-atV ka i)-6*pZ ka-14.
Proof.
 intro H. pose proof (value_identity ka i) as D. cbv zeta in D.
 assert (Y:fZ ka=16*p4 (P0K ka)).
 { rewrite fZ_pow by exact H. replace (P0K ka+2)%nat with (S (S (P0K ka))) by lia.
   rewrite <-p4_eq,!fourS. ring. }
 assert (M:15*(arriveV ka i+p4 (S (baseE ka)))-bA15 ka a=
   15*(32*p4 (P0K ka)*(KzK ka a-atV ka i)-6*pZ ka-14)).
 { unfold bA15. rewrite Y,D. ring. }
 lia.
Qed.
