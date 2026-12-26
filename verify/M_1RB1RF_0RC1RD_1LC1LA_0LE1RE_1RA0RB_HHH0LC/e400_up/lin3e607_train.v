From BusyCoq Require Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e499_train lin3c3_marker lin3e203_ret lin3e216_room lin3e221_loop lin3e223_cycle lin3e223_place lin3e223_return lin3e224_class lin3e224_cross lin3e224_rear lin3e225_contact lin3e225_short lin3e227_above lin3e359_end lin3e359_return lin3e35_kap lin3e360_open lin3e366_join lin3e371_drain lin3e371_end lin3e371_tower lin3e494_front lin3e498_band lin3e499_contact lin3e92_inv lin3e398_chain lin3e240_guard lin3e607_joinv lin3e606_debit lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition tag28 n Fb R d lim src :=
 let ka:=level n in let z:=depthD ka in let e:=throughD ka z in
 let b:=balanced ka (remT ka 12 3) in
 exists f W s x u v j h, within lim h /\
 let y:=upperRemainder ka s (cycleRear ka 12 1 W) in
 (d-power (next_size (P0K ka))-power z<=Z.of_nat f /\
  2*p4 z<=Z.of_nat W<=120*p4 z)%Z /\
 carryData ka 12 1 s x /\ carryData ka 20 3 u v /\
 smallTrain ka z y f /\ highBand ka b /\
 (p4 (S e)<=Z.of_nat j /\ Z.of_nat f-power e<=Z.of_nat h /\
 Z.of_nat j=endToken (qHigh ka) z (upperDebt ka b y) (upperMass ka b y) /\
 Z.of_nat h=Z.of_nat f-debtR e (endValue (qHigh ka) z (upperDebt ka b y)))%Z /\
 src -[tm]->+ underToken (from_index (S n) Fb 28) (stripe ka 26 5) (bigToken u v) j (trainE e h R).
Theorem preserve_return n Fb R d lim src : 6<=level n -> towerBudget (level n) d ->
 tag_join n Fb R d lim src -> tag28 n Fb R d lim src.
Proof.
 intros K Budget (f & W & s & x & u & v & Max & Far & C & V & Y & _ & B & rho & a & Paid & Path).
 set (ka:=level n) in *. set (z:=depthD ka) in *.
 set (y:=upperRemainder ka s (cycleRear ka 12 1 W)) in *.
 set (l:=from_index (S n) Fb 28) in *. set (xs:=stripe ka 26 5) in *.
 set (b:=balanced ka (remT ka 12 3)) in *.
 pose proof (saved_train ka W s x f d K Budget (proj1 Far) (proj2 (proj2 Far)) C (proj1 Y)) as S0'.
 fold y z in S0'. pose proof S0' as (Z0 & (L & H) & Low & Cap & Fund).
 assert (J:4100<=y).
 { pose proof (compare_p4 8 z ltac:(lia)) as Q. change (65536<=p4 z)%Z in Q. clear - Low Q. lia. }
 destruct (contact_band ka z b y rho a l xs (bigToken u v) (mk6 *> end_train z f R)
    ltac:(lia) L B Paid ltac:(lia) Cap) as (Debt & Ready & Contact).
 destruct (train_stop (qHigh ka) z _ _ (highLeft l xs (bigToken u v)) f R Z0
   ltac:(lia) Debt Ready Fund) as (j & h & (A & Eq & T & F) & Last).
 exists f,W,s,x. exists u,v,j,h. split.
 { pose proof (debt_nonnegative (qHigh ka) z (upperDebt ka b y) ltac:(unfold scales4;lia) (proj2 Debt)) as D0.
   unfold within in *. pose proof (fresh_mod (qHigh ka) z (upperDebt ka b y)) as Mod.
   clear - D0 F Max Mod. lia. }
 split;[exact Far|]. split;[exact C|]. split;[exact V|].
 split;[exact S0'|]. split;[exact B|]. split;[exact (conj A (conj T (conj Eq F)))|].
 eapply progress_evstep_trans;[exact Path|]. eapply evstep_trans;[exact Contact|exact Last].
Qed.
