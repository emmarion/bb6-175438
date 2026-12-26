From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e359_return lin3e92_inv lin3e9_unit lin3e360_open lin3e366_join lin3e371_drain lin3e221_loop lin3e222_child lin3e223_place lin3e224_class lin3e494_front lin3e222_pair lin3e224_rear lin3e227_above lin3e497_balance lin3e500_amount lin3e500_join lin3e500_up lin3e492_quick lin3e497_norm lin3e224_balance lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem saved_balance ka i t s m :
 (6<=ka)%nat -> (2*(2+t)+5<=i /\ i+14<=12*ka)%nat ->
 amount_ok ka i t -> carryData ka (i+8) (S (S t)) s m ->
 Z.of_nat (afterChild ka (saved_gap ka i t))-Z.of_N (bOf (above ka) s)=
 balanced ka (remT ka i (2+t)).
Proof.
 intros K H (L & T) C.
 destruct (direct_data ka (i+8) (S (S t)) s m K ltac:(lia) C) as (_ & _ & U).
 pose proof (affine_balance ka _ (remT ka (i+8) (2+S (S t))) _ ltac:(lia) T) as V.
 unfold saved_gap. rewrite (direct_rear ka (i+8) (S (S t)) _ K ltac:(lia) L).
 unfold balanced. rewrite <-(shift_direct ka i t ltac:(lia) ltac:(unfold expOK;lia)).
 clear - V U. lia.
Qed.
Local Open Scope nat_scope.
Definition saved_rise n Fb R i t j h src :=
 let ka:=level n in let e:=throughD ka (depthD ka) in
 let b:=i+8 in let u:=S (S t) in let g:=saved_gap ka i t in
 amount_ok ka b u /\
 (p4 (upperP ka)<=2*Z.of_nat (afterChild ka g))%Z /\
 exists s m, carryData ka b u s m /\
 (Z.of_nat (afterChild ka g)-Z.of_N (bOf (above ka) s))%Z=balanced ka (remT ka i (2+t)) /\
 src -[tm]->+ ascent ka (from_index (S n) Fb (i+16)) (stripe ka (b+6) (S (S u)))
      s m g (savedRear j (trainE e h R)).
Theorem rise_saved n Fb R i t j h src d :
 let ka:=level n in
 6<=ka -> 2*(2+t)+5<=i -> i+14<=12*ka ->
 2*S (ka+d)<=P0K ka -> next_test_at ka (i+8) (2+S (S t)) d=true ->
 amount_ok ka i t -> saved_paid n Fb R i t j h src ->
 saved_rise n Fb R i t j h src.
Proof.
 intros ka K I J D T A ((W & G) & (F & Q) & rho & m & Paid & Path).
 set (b:=i+8) in *. set (u:=S (S t)) in *.
 destruct (tested_ascent ka b (2+u) d (produced ka b u) rho m (saved_gap ka i t)
   (from_index (S n) Fb (i+16)) (stripe ka (b+6) (S (S u)))
   (savedRear j (trainE (throughD ka (depthD ka)) h R)) K ltac:(lia)
   ltac:(unfold b,u,expOK;lia) ltac:(unfold b;lia) D T W Paid G F) as (_ & s & x & C & Move).
 split;[exact (amount_from_child ka b u s x K ltac:(unfold b,u;lia) C)|].
 split;[exact Q|]. exists s,x. split;[exact C|].
 split;[exact (saved_balance ka i t s x K (conj I J) A C)|].
 eapply progress_trans;[exact Path|exact Move].
Qed.
