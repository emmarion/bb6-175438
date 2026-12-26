From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3e36_resK lin3e203_ret lin3e356_width lin3e9_inv lin3e20_zone lin3e115_entry lin3e361_train lin3e361_end lin3e361_zero lin3e360_open lin3e359_end lin3e362_room lin3e362_gate lin3e359_size lin3e365_budget lin3e365_start lin3e365_anchor lin3e363_gap lin3e220_front lin3e220_merge lin3e222_child lin3e222_values lin3e364_test lin3e213_pair lin3e365_merge lin3e365_bound lin3e365_ceiling.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e365_odd lin3e407_stack lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem stack_budget_tag m Fb R d lim src :
 5<=i0K (S m+2) -> regular_stack_tag m Fb R d lim src ->
 let ka:=S m+2 in let p:=P0K ka in let q:=next_size p in
 exists v h, (p4 (S q)<=Z.of_nat v<=3*p4 (S q) /\ tagged lim (d-power q) h)%Z /\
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
Definition returned12_tag m Fb R d lim src a :=
 let ka:=S m+2 in let p:=P0K ka in let q:=next_size p in
 let i:=i8K ka a in let l:=from_index m Fb 12 in
 exists v h c b g, (p4 (S q)<=Z.of_nat v<=3*p4 (S q) /\ tagged lim (d-power q) h)%Z /\
 anchored ka a v c b g /\
 let w:=rear10 ka a g in let t:=remainE (PK ka) g b in let r:=suffix12 m R h in
 exists s n, childNumbers ka i 3 w s n /\
 let dst:=ascent ka l (kept ka i) s n t r in
 src -[tm]->+ dst /\
 oddStop (above ka) s n (N.of_nat (afterChild ka t)) (ls l (btoks (kept ka i))) r dst.
Theorem return_to_train_tag m Fb R d lim src nn a k0 u k :
 let ka:=S m+2 in
 5<=i0K ka -> fitsK ka nn -> a+6<=nn -> i0K ka+a=6 ->
 can_enter ka a -> permit3 ka (i8K ka a) -> exceeds ka a ->
 allowed ka a k0 u k -> regular_stack_tag m Fb R d lim src -> returned12_tag m Fb R d lim src a.
Proof.
 intros ka J F A I C Test E D Start.
 assert (H:3<=ka) by (unfold ka;lia).
 destruct (stack_budget_tag m Fb R d lim src J Start) as (v & h & ((Lo & Hi) & Far) & Run).
 destruct (anchor_eight m Fb R nn a v h J F ltac:(lia) I Lo) as (c & b & g & X & Next).
 destruct (anchor_merge m Fb R nn a v h c b g J F A I C Test E X)
   as (rho & n & (W & Paid & Hit) & Step).
 fold ka in Lo,Hi,Far,X,W,Paid,Hit,Step.
 pose proof X as (B & _ & _ & G & P & _ & _ & L).
 set (t:=remainE (PK ka) g b) in *.
 assert (Y0:sizeE (PK ka)=sizeM ka) by (unfold sizeE,tailSize,sizeM,PEof;lia). rewrite Y0 in L.
 destruct (child_transition ka a k0 u k c g rho n _ _ t H D B G W Paid Hit L)
  as (_ & s & z & Num & Up).
 pose proof (adjusted_bound ka a g H C Test P) as Limit.
 pose proof (gap_ceiling ka a v c b g H J X) as Room. fold t in Room.
 pose proof (available ka v H Hi) as U.
 exists v,h,c,b,g. split;[exact (conj (conj Lo Hi) Far)|]. split;[exact X|].
 exists s,z. split;[exact Num|]. split.
 - eapply progress_trans;[exact Run|]. eapply progress_trans;[exact Next|].
   eapply progress_trans;[exact Step|exact Up].
 - destruct Hit as ((_ & Y & _) & _).
   apply (next_stop _ _ _ _ _ _ _ _ _ _ H Num (conj Y Limit)).
   rewrite nat_N_Z. exact (Z.le_trans _ _ _ Room U).
Qed.
