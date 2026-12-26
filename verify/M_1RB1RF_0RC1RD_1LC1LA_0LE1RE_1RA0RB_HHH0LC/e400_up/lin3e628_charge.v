From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump lin3e190_merge lin3e213_train lin3e233_middle lin3e233_train lin3e38_lvk lin3r20_round lin3t_round lin3e426_down lin3e213_contact lin3e233_end lin3e247_paid lin3e366_train lin3e82_word lin3m2_ahalf lin3b2_rle lin3e107_cfold lin3e216_room lin3e233_pass lin3e234_fall lin3e628_mark lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem wide_returned_large q p I b B a :
 let z:=z3 q p in let f:=(3+z)%nat in
 wide_scales3 q p -> middle q I -> Z.of_nat b<=Z.of_nat B+p4 p ->
 Z.of_N a=5+Z.of_nat B+(-32*train3 p I-48+128*p4 z-Z.of_nat b)+
    lin3e190_merge.bias [] f tE ->
 p4 f<=4*Z.of_N (a-2).
Proof.
 intros z f H M D E.
 pose proof (proj2 (proj2 (wide_train3_range _ _ _ H M))) as R. fold z in R.
 pose proof (proj2 (wide_end3_price _ _ H)) as K. fold z in K.
 assert (F:5<=Z.of_nat z) by (unfold z,z3;destruct H;lia).
 pose proof (lin3e38_lvk.p4_lin z ltac:(lia)) as L. rewrite <-p4_eq in L.
 assert (Y:p4 f=64*p4 z).
 { change (p4 (S (S (S z)))=64*p4 z). rewrite !fourS. lia. }
 assert (G:lin3e190_merge.bias [] f tE= -4*Z.of_nat f-8).
 { unfold lin3e190_merge.bias,normal. cbn [baseF tlen tc length]. lia. }
 rewrite G in E. assert (A:Z.of_nat f=3+Z.of_nat z) by (unfold f;lia).
 lia.
Qed.
Local Open Scope nat_scope.
Lemma wide_room_after q p I b W Z v :
 let f:=sizeD q p in let V:=final_val q p I b in let g:=N.to_nat Z+(b-paid4 p) in
 wide_scales3 q p -> middle q I -> (16*p4 f<=Z.of_nat b)%Z ->
 Rep (after3 q p I (paid4 p)) W Z ->
 data KE [] f V (full KE [] W v g) W v g /\
 (8*p4 f<=base f-V-Z.of_nat (cOv f))%Z.
Proof.
 intros f V g A M H (X & L & _ & E).
 destruct (wide_train3_range q p I A M) as (_ & B & J).
 destruct (wide_end3_price q p A) as (_ & D).
 set (z:=z3 q p) in *.
 change (length W=f) in L.
 change (Eh [] W=(-32*train3 p I-48+128*p4 z-Z.of_nat (paid4 p)+Z.of_N Z)%Z) in E.
 unfold Eh in E. change (hv []) with 0%Z in E. rewrite Z.mul_0_l,Z.sub_0_r in E.
 assert (F:f=S (S (S z))) by reflexivity.
 assert (K:5<=z) by (unfold z,z3;destruct A;lia).
 pose proof (lin3e38_lvk.p4_lin z K) as T. rewrite <-p4_eq in T.
 pose proof (paid4_eq p) as U.
 assert (R:(p4 f=64*p4 z)%Z) by (rewrite F,!fourS;lia).
 pose proof (base_range f) as C. pose proof (proj1 (cOv_spec f)) as O.
 unfold final_val in V. fold z in V.
 split.
 - split;[exact X|]. split;[reflexivity|]. split;[exact L|].
   split;[unfold room,g;lia|]. split;[unfold g,V;lia|reflexivity].
 - unfold V. lia.
Qed.
Lemma wide_last_charge q p I B a :
 let z:=z3 q p in let f:=sizeD q p in
 wide_scales3 q p -> middle q I ->
 (Z.of_nat B<=8*p4 q+Z.of_nat (olen1 (lastObj p (paid4 p))))%Z ->
 (Z.of_N a=5+Z.of_nat B+final_val q p I (paid4 p)+lin3e190_merge.bias [] f tE)%Z ->
 (Z.of_N a<=4*p4 f)%Z.
Proof.
 intros z f Scale Mid Bound Eq.
 destruct (wide_train3_range _ _ _ Scale Mid) as (_ & Low & High).
 assert (Q:5<=q /\ S (S p)<=q /\ q<=z) by (unfold z,z3;destruct Scale;lia).
 pose proof (compare_p4 q z ltac:(lia)).
 pose proof (compare_p4 (S (S p)) q ltac:(lia)).
 pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as Hlin. rewrite <-p4_eq in Hlin.
 pose proof (mass_formula (S (S p))).
 change (Z.of_nat B<=8*p4 q+Z.of_nat (trainMass (S (S p))+(15+N.to_nat (N.of_nat (paid4 p)))))%Z in Bound.
 assert (A:(p4 f=64*p4 z)%Z) by (change (p4 (S (S (S z)))=64*p4 z)%Z;rewrite !fourS;lia).
 assert (G:(lin3e190_merge.bias [] f tE= -4*Z.of_nat f-8)%Z).
 { unfold lin3e190_merge.bias,normal. cbn [baseF tlen tc length]. lia. }
 unfold final_val in Eq. fold z in Low,High,Eq. rewrite G in Eq. lia.
Qed.
Theorem wide_bounded_after q p I W Z v l :
 let f:=sizeD q p in
 wide_scales3 q p -> middle q I -> Rep (after3 q p I (paid4 p)) W Z ->
 (Z.of_nat (full KE [] W v (N.to_nat Z))<=8*p4 q+Z.of_nat (olen1 (lastObj p (paid4 p))))%Z ->
 exists a, (2<=a)%N /\ (p4 f<=4*Z.of_N (a-2))%Z /\
 (Z.of_N a<=4*p4 f)%Z /\
 cfgS (after3 q p I (paid4 p)) W l v ([S0]^^(N.to_nat Z) *> 0inf)
 -[tm]->+ bare f l a.
Proof.
 intros f A M R Bound.
 set (b:=Z.to_nat (16*p4 f)).
 assert (H:(16*p4 f<=Z.of_nat b)%Z) by (unfold b;pose proof (four_pos f);lia).
 set (V:=final_val q p I b). set (g:=N.to_nat Z+(b-paid4 p)).
 set (B:=full KE [] W v g).
 destruct (wide_room_after q p I b W Z v A M H R) as (D & J). fold f V g B in D,J.
 destruct (discard KE [] f V B W v g l 0inf ltac:(discriminate) D)
  as (s & m & h & _ & K & Y & U & Run).
 pose proof (four_pos f).
 destruct (even_fall f s m h V B K Y U ltac:(lia)) as (X & L & T).
 eexists. split;[exact L|]. split.
 - refine (wide_returned_large q p I b B _ A M _ X).
   pose proof (paid4_eq p). unfold B,full,g. lia.
 - split.
   { refine (wide_last_charge q p I _ _ A M Bound _). unfold B,full,g,V,final_val in X.
     unfold full,final_val. pose proof (paid4_eq p). assert (p4 p<=p4 f)%Z by (apply compare_p4;unfold f,sizeD,z3;lia).
     fold f b in X |- *. lia. }
   specialize (T l [] 0inf). unfold overflow3 in T. rewrite zeros_inf in T.
   unfold packet in Run. rewrite zeros_inf in Run |- *.
   exact (evstep_progress_trans _ _ _ _ Run T).
Qed.
