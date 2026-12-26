From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3w_wipe lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3e203_ret lin3e356_width lin3e360_open lin3e359_return lin3e359_end lin3e359_size lin3e359_stack lin3e365_budget lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition start4_at m Fb R v h :=
 let p:=P0K (S m+2) in
 lin3w_wipe.CHr (from_index m Fb 4) [2;v] [Tp] (trainE (next_size p) h R).
Theorem stack_budget m Fb R d src :
 5<=i0K (S m+2) -> regular_stack m Fb R d src ->
 let ka:=S m+2 in let p:=P0K ka in let q:=next_size p in
 exists v h, (p4 (S q)<=Z.of_nat v<=3*p4 (S q) /\ d-power q<=Z.of_nat h)%Z /\
 src -[tm]->+ start4_at m Fb R v h.
Proof.
 intros J (c & x & y & u & b & v & h & C & D & Y & _ & U & _ & A & E & (V & G) & Run) ka p q.
 assert (K:3<=ka) by (unfold ka;lia).
 assert (P:10<=p) by (unfold p;pose proof (PZ ka K);pose proof (lZ ka K);lia).
 fold ka p q in C,D,Y,U,A,E,V,G,Run. fold ka in J.
 pose proof (proj2 (regular_supply ka 0 c x y K ltac:(lia) C D Y)) as L.
 pose proof (initial_budget p u (pair_width ka 2) _ P (proj2 U) (early_width ka 2 K ltac:(lia)) L) as T.
 pose proof (returned_bound p _ P A) as F. fold q in F,T.
 exists v,h. split;[split;[clear - E V T F;lia|exact G]|exact Run].
Qed.
