From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e82_word.
Import ListNotations.
From L3 Require Import lin3e17_val lin3e116_abs lin3e197_turn lin3e197_dash lin3e209_supply lin3e213_train lin3e214_end lin3e359_turn lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma train_margin a b I T :
 1<=a -> 248*(4*a)<=I<=2*b-498*(4*a) ->
 15*T=15*a*(I+2)-8*a*a-22 ->
 100*a<=T<=2*(a*b)-100*a.
Proof.
 intros A H E.
 pose proof (Z.mul_le_mono_nonneg_l _ _ a ltac:(lia) (proj1 H)) as L.
 pose proof (Z.mul_le_mono_nonneg_l _ _ a ltac:(lia) (proj2 H)) as U.
 pose proof (Z.mul_le_mono_nonneg_l _ _ a ltac:(lia) A) as R. ring_simplify in E. ring_simplify in L. ring_simplify in U. ring_simplify in R. split;ring_simplify;lia.
Qed.
Lemma regular_train p J : (10<=p)%nat -> windowV p J ->
 let q:=tsize p in let z:=(2*p)%nat in let V:=tailV p J in
 vtrain (K1,[],q,V) (dtsN z)=Some (K1,[],(z+q)%nat,trv z V) /\
 bres (trv z V)=2%nat /\
 100*p4 z<=trv z V<=2*p4 (z+q)-100*p4 z.
Proof.
 intros H W q z V. destruct (regular_turn _ _ H W) as (_ & B & K).
 replace (wide p) with (S z) in K by (unfold wide,z;lia). rewrite base_scale,fourS in K. fold q V in K. fold V in B.
 assert (ZP: (2<=z)%nat) by (unfold z;lia).
 pose proof (four_pos z) as Pos.
 split.
 - clearbody q z V. destruct z as [|[|t]];try lia.
   rewrite dtsN_S. cbn [vtrain].
   rewrite (vmk_first [] q V t B ltac:(unfold lval;cbn [hv];lia)).
   rewrite (vtrain_dts K1 (or_introl eq_refl) [] t (S q) (I1of V t) (bres2 _ (bres_step V (S t)))).
   assert (T:thr t (lval [] (S q) (I1of V t))=true).
   { apply thr_suff. unfold lval,I1of. cbn [hv]. rewrite <-!p4_eq.
     rewrite base_scale in K,Pos. rewrite base_scale. lia. }
   rewrite T. replace (S t+S q)%nat with (S (S t)+q)%nat by lia.
   change (trv (S (S t)) V) with (trv (S t) (4*V+6-2*4^Z.of_nat (S (S t)))).
   unfold I1of. replace (4*V+4-(2*4^Z.of_nat (S (S t))-2)) with (4*V+6-2*4^Z.of_nat (S (S t))) by ring. reflexivity.
 - split;[destruct z;[lia|apply bres_trv]|].
   rewrite p4plus. apply (train_margin _ _ V);[lia|lia|apply trv_formula].
Qed.
