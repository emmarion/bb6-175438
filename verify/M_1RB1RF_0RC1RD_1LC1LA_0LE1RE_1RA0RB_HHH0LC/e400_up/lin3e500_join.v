From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e137_cnt.
Import ListNotations.
From L3 Require Import lin3e359_return lin3e359_end lin3e360_open lin3e366_join lin3e371_drain lin3e221_loop lin3e486_front lin3e220_merge lin3e222_guard lin3e222_child lin3e223_place lin3e203_ret lin3e494_front lin3e222_pair lin3e38_cyc lin3e227_above lin3e499_train lin3e496_relay lin3e500_relay lin3e500_amount lin3e500_price lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition saved_budget ka j h d :=
 let z:=depthD ka in let e:=throughD ka z in
 (p4 (S e)<=Z.of_nat j<=16*p4 e /\
 d-power (next_size (P0K ka))-power z-power e<=Z.of_nat h)%Z.
Definition saved_input n Fb R i t j h :=
 let ka:=level n in let e:=throughD ka (depthD ka) in
 underToken (from_index (S n) Fb (i+8)) (stripe ka (i+6) (S (S t)))
    (saved_amount ka i t) j (trainE e h R).
Theorem from_return n Fb R d src :
 6<=level n -> returned28 n Fb R d src ->
 let ka:=level n in
 amount_ok ka 20 3 /\
 exists j h, saved_budget ka j h d /\ src -[tm]->+ saved_input n Fb R 20 3 j h.
Proof.
 intros K (f & W & s & x & u & v & j & h & (Far & _) & _ & C & Small & B & (J & H & V & _) & Path) ka.
 fold ka in K,C,Far,J,H,V,Small,B,Path.
 split;[exact (amount_from_child ka 20 3 u v K ltac:(lia) C)|].
 exists j,h. split.
 - unfold saved_budget. cbv zeta. split;[split;[exact J|]|clear - H Far;lia].
   rewrite V. exact (train_price _ _ _ _ _ K Small B).
 - unfold saved_input. rewrite (saved_exact ka 20 3 u v K ltac:(lia) C) in Path. exact Path.
Qed.
Lemma four_from n Fb i : i+16<=cntA (S n) false ->
 from_index (S n) Fb (i+8)=four_pairs (level n) i (from_index (S n) Fb (i+16)).
Proof.
 intro I. unfold from_index.
 replace (cntA (S n) false-(i+8)) with (8+(cntA (S n) false-(i+16))) by lia.
 rewrite seq_app. replace (i+8+8) with (i+16) by lia.
 unfold four_pairs,two_in. cbn [seq List.map app].
 replace (i+6+2) with (i+8) by lia.
 replace (i+8+2) with (S (S (i+8))) by lia.
 replace (i+8+4) with (S (S (S (S (i+8))))) by lia.
 replace (S (S (i+8))+2) with (S (S (S (S (i+8))))) by lia.
 replace (S (S (S (S (i+8))))+2) with (S (S (S (S (S (S (i+8))))))) by lia.
 reflexivity.
Qed.
Definition saved_paid n Fb R i t j h src :=
 let ka:=level n in let e:=throughD ka (depthD ka) in
 let b:=i+8 in let u:=S (S t) in let w:=produced ka b u in let g:=saved_gap ka i t in
 (4100<=w /\ Z.of_nat w=cycleGap ka b (2+u)) /\
 (ccUK ka<=Z.of_nat g /\ p4 (upperP ka)<=2*Z.of_nat (afterChild ka g))%Z /\
 exists rho m, paidM ka (b+6) (S (S (2+u))) rho m /\
 src -[tm]->+ mergedM ka (from_index (S n) Fb (i+16)) (stripe ka (b+6) (S (S u))) w
   (olderGap ka g (savedRear j (trainE e h R))) rho m.
Theorem pay_saved n Fb R i t j h src :
 let ka:=level n in
 6<=ka -> 2*(2+t)+5<=i -> i+14<=12*ka -> 2+t+4<=9 ->
 i+16<=cntA (S n) false ->
 (3*p4 (upperP ka)<=Z.of_N (saved_amount ka i t))%Z -> 3<=j ->
 src -[tm]->* saved_input n Fb R i t j h -> saved_paid n Fb R i t j h src.
Proof.
 intros ka K I J T L A Y Path. unfold saved_input in Path. rewrite four_from in Path by exact L.
 destruct (through_saved ka i t (saved_amount ka i t) j (from_index (S n) Fb (i+16))
   (trainE (throughD ka (depthD ka)) h R) K I J T A Y) as (G & D & rho & b & M & Move).
 split;[exact G|]. split;[exact D|]. exists rho,b. split;[exact M|].
 eapply evstep_progress_trans;[exact Path|exact Move].
Qed.
