From BusyCoq Require Individual62 TM.
From L3 Require lin3x75_room lin3f16_price lin3e213_train lin3e93_sweep lin3v09_head lin3f01_site lin3b2_rle lin3e137_cnt lin3e20_zone lin3e220_choice lin3e221_blocks lin3e221_full lin3e221_loop lin3e222_pair lin3e223_cycle lin3e223_place lin3e223_token lin3e224_class lin3e224_rear lin3e308_gate lin3e308_test lin3e35_kap lin3e368_origin lin3e36_res lin3e36_resK lin3e37_lean lin3e449_law lin3e450_amount lin3e450_trail lin3e502_date lin3e525_relay lin3e526_path lin3e548_count lin3e699_bound lin3e699_guard lin3e700_space lin3e703_balance lin3e703_open lin3e704_hidden lin3e704_size lin3e712_rest lin3e787_after lin3e787_pair lin3e787_shift lin3e787_site lin3e787_stop lin3e787_visit lin3e83_law lin3e91_chain lin3e92_crossz lin3e92_inv lin3e96_ind lin3e9_inv lin3f01_enter lin3f01_trail lin3k_phi lin3r_round lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3b2_rle lin3e9_inv lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place lin3e525_relay lin3e526_path lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e502_date lin3e700_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e223_cycle lin3e224_rear lin3e91_chain lin3e699_guard lin3e699_bound lin3e712_rest lin3e787_visit.
Local Open Scope nat_scope.
Local Opaque lastTurn lastRear previousGaps.
From L3 Require Import lin3e221_blocks lin3e787_shift lin3e787_stop lin3e787_pair.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll pairSite beforeShift.
From L3 Require Import lin3e37_lean lin3e137_cnt lin3e220_choice lin3e221_full lin3e222_pair lin3e223_token lin3e223_cycle lin3e223_place lin3e224_rear lin3e221_blocks lin3e308_gate lin3e308_test lin3e368_origin lin3e36_res lin3e36_resK lin3e92_inv lin3e83_law lin3e35_kap lin3e449_law lin3e450_trail lin3e502_date lin3e525_relay lin3e700_space lin3e703_open lin3e703_balance lin3e704_size lin3e704_hidden lin3e787_after lin3e787_site lin3e450_amount lin3e548_count lin3e699_bound lin3e92_crossz lin3e96_ind lin3e526_path lin3e224_class lin3e91_chain lin3e787_stop lin3e787_shift lin3e787_pair lin3f01_trail lin3f01_enter.
Local Open Scope nat_scope.
Local Transparent pairSite beforeShift.
Local Opaque trainRuns olderRuns trailIndex tailAt headFits.
From L3 Require Import lin3f01_site.
Local Transparent lin3e787_shift.beforeShift.
(* lin3xp1_site: from the pair's place to the trail for CrossOne WITHOUT headFits (which fails for a lean head) and without any bound on R:
   the closing gap is bigToken - 2, and lin3x75_room.room_token (129) gives the lean place's room in it at every refused crossing.  Proof text of lin3f01_site.tail_one. *)
Theorem tail_one_any n q rear c :
 let ka:=level n in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) CrossOne ->
 beforeShift n q rear c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear CrossOne dst.
Proof.
 intros ka Room Test (A & s & x & Bs & a0 & R0 & C & G & Ge & Gap & ->).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 destruct Room as (L & _ & _).
 fold ka in K,J,E,I0,F,L,A,C,Gap |- *.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test.
 pose proof (four_valid _ _ _ E) as V.
 destruct (index_facts ka k 0 I0) as (_ & A4 & X & Ei & Ea).
 replace (k+0) with k in A4,X,Ei,Ea by lia.
 set (a:=trailIndex ka k) in *. set (i:=i0K ka+(a-2)) in *.
 assert (Ej:i+2=j) by lia.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (g:=(bigToken s x-2)%N).
 set (l:=Lres (S n) (Fb1R (S n))).
 assert (Pay:(L6K ka<=g)%N).
 { exact (big_gap ka _ (proj1 (base_data _ _ _ _ _ K (ordinary_gates _ _ _ K A) C))). }
 assert (V1:valOKh ka i (d+1)).
 { replace (d+1) with (2+(d-1)) by (unfold d;lia). apply V. unfold d in *. lia. }
 assert (Cap:(capK ka<=tokJ ka i (d+1))%Z).
 { destruct A as (_ & _ & _ & (En & _)).
   replace (20+8*q+8+6) with i in En by lia.
   exact (proj2 (enable_down ka i _ (d+1) K En ltac:(unfold d;lia))). }
 pose proof (hidden_trail ka _ a d g O
    (restAt ka false (cntA (S n) false) k l) Bs a0 R0
    K F ltac:(lia) ltac:(unfold d;lia)) as Start.
 cbv zeta in Start. fold i in Start. specialize (Start V1 Cap G Ge Gap).
 assert (Ex:expOK i (2+d)).
 { unfold largeExp in E. unfold expOK. lia. }
 assert (Price:(2^pK ka<=1280*Yq ka i (2+d))%Z).
 { apply (cross_fail ka i d K);[rewrite Ej;apply V;lia|exact Ex|rewrite Ej;exact Test]. }
 assert (Ec:freeLeft n (Fb1R (S n)) q=
   ls (restAt ka false (cntA (S n) false) k l) (btoks (blocks ka i d))).
 { cbv beta iota zeta delta [freeLeft]. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) L).
   replace (20+8*q+8+6) with i by lia.
   replace (S (S (S (S (3+2*q))))) with d by (unfold d;lia). reflexivity. }
 rewrite Ec.
 assert (G3:(3*lin3e93_sweep.p4 (upperP ka)<=Z.of_N g+2)%Z).
 { destruct (lin3f16_price.carried_token ka _ _ s x K A C) as ((T1 & _) & _).
   assert (Eg:Z.of_N g=(Z.of_N (bigToken s x)-2)%Z) by (unfold g;rewrite N2Z.inj_sub;[reflexivity|unfold bigToken;lia]).
   pose proof (lin3e213_train.four_pos (upperP ka)) as Fp. rewrite <-Eg in T1. clear - T1 Fp. lia. }
 pose proof (lin3x75_room.room_token ka i d g K ltac:(unfold d;lia) Ex Price G3) as Fits.
 destruct (lin3v09_head.finish_cross_room n l k a d g O _ A4 ltac:(unfold d;lia) X ltac:(lia) Ex Price (or_intror Fits) Pay Start)
   as (dst & Run & End).
 exists dst. split;[exact Run|].
 exists k,a,d,g,O. split;[|exact (conj Pay End)].
 split;[reflexivity|]. exists s,x. split;[exact C|]. cbv zeta.
 repeat split;reflexivity.
Qed.
