From L3 Require lin3e20_zone lin3e223_place lin3e236_deposit lin3e252_amount lin3e252_formula lin3e252_poly lin3e252_range lin3e27_geo lin3e35_kap lin3e39_inst lin3e514_deficit lin3e522_origin lin3e538_residue lin3e538_size lin3e555_age lin3e555_pair lin3e9_inv.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e27_geo.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e9_inv lin3e20_zone lin3e223_place.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e522_origin lin3e514_deficit.
Local Open Scope Z_scope.
Local Opaque lin3e522_turn.stretched.
Local Open Scope Z_scope.
Local Opaque highAge lin3e229_hit.hitY.
From L3 Require Import lin3e555_age.
From Coq Require Import Znumtheory.
From L3 Require Import lin3e252_amount lin3e252_formula lin3e252_range lin3e252_poly lin3e236_deposit lin3e538_residue lin3e538_size lin3e39_inst lin3e555_pair.
Local Open Scope Z_scope.
Local Opaque budget4 lift4 lam3 kap3K weight4 lamT kapT.
Lemma update_charge P y b m q z L w l f g a u v :
 15*(-3*P-9-y)=f+a+u*m ->
 15*b= -(l-1)*a+v*m ->
 L-1=w*(l-1) ->
 let r:=18*P+17-64*(q*m)+10*y+(g+q*m*z)*b in
 let s:=w*(10+(l-1)*(g+q*m*z))*b in let A:=(10+(l-1)*g)*a in
 exists i j,15*(-3*(4*P+8)-9-r)=600+10*f+A+i*m /\
     15*s= -(L-1)*A+j*m.
Proof.
 intros E V W r s A.
 exists (10*u-g*v+15*q*(64-z*b)),(w*((10+(l-1)*g)*v+(l-1)*q*z*(15*b))).
 split.
 - replace (15*(-3*(4*P+8)-9-r)) with
     (600+10*(15*(-3*P-9-y))-g*(15*b)+15*q*(64-z*b)*m) by (unfold r;ring).
   rewrite E,V. unfold A. ring.
 - replace (15*s) with (w*((10+(l-1)*g)*(15*b)+(l-1)*q*z*(15*b)*m)) by (unfold s;ring).
   rewrite W,V. unfold A. ring.
Qed.
Lemma fourth_weight : lamT 2-1=weight4*(lam3-1).
Proof. reflexivity. Qed.
Definition tilt k a b := lin3e538_size.multiplier*(muL lam3^Z.of_nat b*variation k (2+2*a)).
Definition slopeBase k := 600+10*floorPart k.
Definition baseShift k := -3*Z.of_nat (Pnx (upstairs k))-9.
Lemma transferred_pair k a b h :
 (60<=k)%nat -> (2*S h<=P0K k)%nat ->
 let y:=budget4 k (ageValue k a b) in
 exists u v,15*(baseShift k-y)=slopeBase k+tilt k a b+u*mZ h /\
  15*vL (lamT 2) (kapT k 2) y= -(lamT 2-1)*tilt k a b+v*mZ h.
Proof.
 intros K W y. destruct (history_pair k a b h K W) as (u & v & E & V).
 set (P:=upstairs k). assert (T:(S h<=P)%nat) by (unfold P,upstairs,upperP,Pnx,PK;lia).
 destruct (pow4_div _ _ T) as [q Q]. fold (mZ h) in Q.
 destruct (lift4_zero (4^Z.of_nat P)) as [z Z0].
 unfold y. rewrite (fourth_factor k _ ltac:(lia)),(fourth_shift k _ ltac:(lia)),(cost_const4 k ltac:(lia)).
 change (front3 k) with P. rewrite Z0,Q.
 unfold baseShift. fold P. replace (Z.of_nat (Pnx P)) with (4*Z.of_nat P+8) by (unfold Pnx;lia).
 exact (update_charge (Z.of_nat P) _ _ _ q z _ _ _ _ (lift4 0) _ _ _ E V fourth_weight).
Qed.
