(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d31_to_e16_pi d40_to_r20_jumpc e184_to_e227_upper e224_to_e483_uniform e227_to_e335_child e229_to_e302_slope e27_to_e28_merge
 e27_to_xv8_fall e30_to_e40_chk e38_to_e772_index e499_to_e512_hit e503_to_e537_digit e92_to_e509_factor.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e516_value.
Import lin3e27_geo lin3e511_scale lin3e238_poly lin3e238_range.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e230_cost.thirdGap lin3e38_k2.kap2K lin3e223_place.upperP lin3e9_unit.KR lin3e27_merge.OGc
 lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3
 lin3e237_amount.budget3.
Definition boost := 10+(lam2-1)*lift3 0.
Definition bump d := boost*weight d (d-1).
Definition smallPart d := 6400+87*bump d.
Definition highPart d := 32000+30*bump d.
Lemma lift_zero a : exists b,lift3 a=lift3 0+a*b.
Proof.
 exists ((365464800995110093780927098983457557850227834880000*a^2-
 41793060022660695585263629879170058240*a-9558566851143244999296128)*weight3).
 unfold lift3,slope3. ring.
Qed.
Lemma adjust u k l f p a w M b c :
 15*u= -f-(87+30*a)*w+M*b -> 15*k=(lam2-1)*f+M*c ->
 f=5960*a+115 -> 3*p=184*a-40 ->
 15*(-3*(4*p+8)-9-(18*p+17+10*u+l*vL lam2 k u))=
 6400+87*((10+(lam2-1)*l)*w)+a*(32000+30*((10+(lam2-1)*l)*w))
 -M*(10*b+l*((lam2-1)*b+c)).
Proof.
 intros U K -> P.
 replace (15*(-3*(4*p+8)-9-(18*p+17+10*u+l*vL lam2 k u))) with
   (-150*(3*p)-750-10*(15*u)-l*((lam2-1)*(15*u)+15*k)) by (unfold vL;ring).
 rewrite P,U,K. ring.
Qed.
Local Transparent lin3e223_place.upperP.
End lin3e516_value.

Module lin3e516_credit.
Import lin3e508_dist lin3e511_scale lin3e510_size lin3e516_value lin3e503_price lin3e508_bound lin3e510_credit lin3e510_spans lin3s7_blk lin3r20_jumpc
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e230_cost.thirdGap lin3e38_k2.kap2K lin3e223_place.upperP lin3e9_unit.KR lin3e27_merge.OGc
 lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3
 lin3e237_amount.budget3.
Definition reach_width d := widthR (spanT (S (S d))).
Lemma bump_bound d :
 1<=bump d /\ 65536*bump d<=p4 (reach_width d).
Proof.
 destruct (weight_bound d (d-1) ltac:(lia)) as [L U].
 assert (B:1<=boost /\ boost<=p4 128).
 { split;apply Z.lt_le_incl;reflexivity. }
 unfold bump. replace (reach_width d) with (128+widthR (spanT d))%nat by
   (unfold reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr;lia).
 rewrite quad_plus. split;nia.
Qed.
Lemma first_credit y : residue15 y 7 6400 ->
 (y mod 1024=768)%N /\ solvent y 0 0 6.
Proof.
 intros [z E]. change (p4 7) with 16384 in E.
 assert (D:(y mod 16384=5888)%N).
 { apply N2Z.inj. rewrite N2Z.inj_mod. change (Z.of_N 16384) with 16384.
   change (Z.of_N 5888) with 5888. pose proof (Z.mod_pos_bound (Z.of_N y) 16384 ltac:(lia)).
   rewrite Z.mod_eq in * by lia. lia. }
 split.
 - pose proof (N.div_mod y 16384 ltac:(lia)). symmetry. apply (N.mod_unique _ _ (16*(y/16384)+5));lia.
 - apply credit_ok. rewrite lowW_mod. change (4^N.of_nat 7)%N with 16384%N.
   rewrite D. apply okb_ok;reflexivity.
Qed.
Lemma third_credit y t ka r a :
 (7<=t<=ka)%nat -> (t<=r)%nat -> 240*Z.of_nat r<=p4 t ->
 residue15 y t 6400 ->
 ~ (15|a) -> -p4 r<=a -> 2*a<=p4 r -> residue15 y ka a ->
 (y mod 1024=768)%N /\ okW (lowW y (ka+r-1)).
Proof.
 intros K T B X A L U Y. destruct (first_credit y (keep15 _ 7 t _ ltac:(lia) X)) as [R0 V].
 split;[exact R0|]. apply credit_ok. intros i I.
 destruct (le_dec i 6) as [D|D];[exact (V i D)|].
 destruct (le_dec (S i) (2*r)) as [J|J].
 { set (e:=Nat.min (S i) t).
   assert (E:(7<=e /\ e<=S i /\ e<=t)%nat) by (unfold e;lia).
   pose proof (quad_le 7 e ltac:(lia)) as R. change (p4 7) with 16384 in R.
   apply (large_step y i e 6400);try lia.
   - destruct (le_dec (S i) t).
     + unfold e. rewrite Nat.min_l by lia. pose proof (scale_bound (S i) ltac:(clear - D;lia));(clear - D H R0;lia).
     + unfold e. rewrite Nat.min_r by lia. lia.
   - exact (keep15 _ e t _ ltac:(lia) X).
   - intros [v Eq]. lia. }
 set (e:=Nat.min (S i) ka).
 assert (E:(r<=e /\ e<=S i /\ e<=ka /\ S i<=2*e)%nat) by (unfold e;lia).
 pose proof (quad_le r e ltac:(lia)).
 pose proof (scale_bound e ltac:(lia)).
 apply (large_step y i e a);try assumption;try lia.
 exact (keep15 _ e ka _ ltac:(lia) Y).
Qed.
End lin3e516_credit.
