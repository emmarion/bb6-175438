(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e17_to_f74_low e184_to_e227_upper e229_to_e302_slope e229_to_e549_four e232_to_e493_land e246_to_h10_exit e246_to_i25_sizes
 e290_to_e549_weight e30_to_e40_chk e38_to_e579_speed e39_to_w08_pow e491_to_e706_join e499_to_e512_hit e516_credit_to_credit e522_to_e566_weight
 e522_to_e567_amount e547_to_h17_limit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e554_factor.
Import lin3e27_geo lin3e302_pure lin3e238_poly lin3e238_range lin3e302_slope.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e257_div.token lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Lemma coefficient3 a :
 multiplier lam2 (128*a) (1024*a^2)=weight3*(10+(lam2-1)*lift3 a).
Proof.
 unfold multiplier,spread,slope,lamNext,muL,lam2,lift3,slope3,weight3. cbv zeta. ring.
Qed.
Lemma factor3 P :
 factor P lam2=weight3*(10+(lam2-1)*lift3 (4^Z.of_nat P)).
Proof.
 unfold factor. rewrite <-coefficient3. f_equal.
 rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z.pow_add_r by lia.
 change (Z.of_nat 2) with 2. change (Z.of_nat 5) with 5.
 rewrite (Z.mul_comm 2),Z.pow_mul_r by lia. ring.
Qed.
End lin3e554_factor.

Module lin3e596_base.
Import lin3e27_geo lin3e38_k2 lin3e38_fin lin3e39_inst lin3e40_l3 lin3e223_place lin3e237_amount lin3e238_small lin3e238_formula lin3e238_range
 lin3e238_capacity lin3e504_hist lin3e504_age lin3e504_band lin3e516_origin lin3e546_order lin3e546_band lin3e546_gate lin3e547_product
 lin3e549_normal lin3e549_second lin3e550_scale lin3e553_scan lin3e554_source lin3e554_factor.
Local Opaque kap2K lam3 kap3K aged lin3h15_e504_hist.due budget3.
Theorem exact_initial k :
 (6<=k)%nat -> initialUpper k=budget3 k (anchor k 2).
Proof.
 intro K. unfold initialUpper. apply recover_price.
 unfold regularPrice. change (lam3^Z.of_nat 0) with 1. rewrite Z.mul_1_l.
 rewrite triple_factor by lia. unfold basePrice,startMass,anchor.
 rewrite factor3,aged_mass. pose proof (due_mass k 2 0 K) as D.
 rewrite Nat.add_0_r in D. rewrite D.
 change (Z.of_nat (2-1)) with 1. change (Z.of_nat 2) with 2. ring.
Qed.
Lemma root_bound k Q j :
 (6<=k)%nat -> (j<=Q)%nat -> (Q<=811)%nat -> (2*j<=811)%nat ->
 old k (S Q) j<=M2K k.
Proof.
 intros K J H B. set (n:=Nat.max Q (2*j)).
 assert (A:fitsLast k n (lin3e259_index.markerAt 2 n)) by
   exact (proj1 (limit_iff _ _ K) (safe_small k n K ltac:(unfold n;lia))).
 assert (E:(j<=lin3e259_index.markerAt 2 n<=n)%nat).
 { unfold lin3e259_index.markerAt. pose proof (Nat.div_mod (n+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (n+1) 2 ltac:(lia)). unfold n in *. lia. }
 assert (V:old k (S Q) j<=old k (S n) j).
 { assert (Q<=n)%nat by (unfold n;lia). clear A E. clearbody n. induction H0 as [|q H0 IH];[lia|].
   exact (Z.le_trans _ _ _ IH (later_index k (S q) j K ltac:(lia))). }
 eapply Z.le_trans;[exact V|]. eapply Z.le_trans;[exact (older_index k (S n) j (lin3e259_index.markerAt 2 n) K ltac:(lia))|exact A].
Qed.
Lemma small_anchor ka : (6<=ka)%nat -> tiny3 ka (anchor ka 2).
Proof.
 intro K. set (d:=2%nat).
 set (j:=(d-1)%nat). set (u:=anchor ka d).
 pose proof (aged_band ka d j ltac:(lia) ltac:(unfold j,d;lia)) as (L & _ & V).
 unfold lo2K in L. unfold u,anchor. fold j.
 pose proof (kap_positive ka ltac:(lia)) as C.
 assert (B:aged ka (11+j) (due ka d)<=M2K ka) by
   exact (root_bound ka 14 12 K ltac:(lia) ltac:(lia) ltac:(lia)).
 split;[lia|]. split;[exact C|].
 apply (room_tiny lam2 _ (aged ka j (due ka d)) _ (M2K ka) eq_refl ltac:(lia) C).
 - unfold M2K. change ((4^Z.of_nat (upperP ka)-(12*Z.of_nat (upperP ka)+16))/4<=4^Z.of_nat (upperP ka)).
   pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP ka)) ltac:(lia)). lia.
 - assert (Y:vL lam2 (kap2K ka) (aged ka (11+j) (due ka d))<=vL lam2 (kap2K ka) (M2K ka))
      by (unfold vL,lam2;lia).
   eapply Z.le_trans;[|exact Y]. rewrite !aged_mass,Nat2Z.inj_add,Z.pow_add_r by lia.
   rewrite <-Z.mul_assoc. rewrite <-aged_mass.
   apply Z.mul_le_mono_nonneg_r;[exact V|apply Z.lt_le_incl;reflexivity].
Qed.
Theorem initial_band ka : (6<=ka)%nat ->
 lo3K ka<=initialUpper ka<=M3K ka /\ 0<=vL lam3 (kap3K ka) (initialUpper ka).
Proof.
 intro K. rewrite exact_initial by exact K.
 exact (third_range ka _ ltac:(lia) (small_anchor ka K)).
Qed.
End lin3e596_base.

Module lin3e596_variation.
Import lin3e27_geo lin3e35_kap lin3e38_k2 lin3e39_inst lin3e223_place lin3e237_amount lin3e238_poly lin3e238_formula lin3e238_range lin3e511_scale
 lin3e511_rem lin3e516_origin lin3e555_age lin3e9_inv lin3e596_base lin3e20_zone lin3e493_match lin3e511_price lin3e514_deficit lin3e516_value
 lin3e522_origin lin3e522_turn lin3e555_pair lin3e93_sweep.
Local Opaque kap2K lam3 kap3K lin3e504_age.aged lin3h15_e504_hist.due budget3.
Lemma budget_variation ka d h : (6<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 exists z, 15*(skew ka-budget3 ka (anchor ka d))=floorPart ka+variation ka d+z*mZ h.
Proof.
 intros K W. unfold skew. rewrite (triple_shift ka _ ltac:(lia)),cost_const by lia.
 set (P:=upperP ka). set (u:=anchor ka d). set (a:=4^Z.of_nat P).
 destruct (paid_low ka d (d-1) (S h) ltac:(lia) W) as [b B].
 destruct (fee_mod ka (S h) ltac:(lia) W) as [c C]. fold u in B.
 unfold lin3h16_e511_rem.comp in B. pose proof (adjust u (kap2K ka) (lift3 0) (fixedFee ka) (Z.of_nat P) (p4 ka) (weight d (d-1)) (p4 (S h)) b c B C eq_refl (upper_level ka ltac:(lia))) as E.
 fold P in E. fold boost in E. fold (bump d) in E. fold (smallPart d) (highPart d) in E.
 destruct (lift_zero a) as [z Z0].
 assert (T:(S h<=P)%nat) by (unfold P,upperP,Pnx,PK;lia).
 destruct (pow4_div _ _ T) as [q Q]. fold a in Q. fold (mZ h) in Q.
 rewrite (p4_eq (S h)) in E.
 change (Z.of_nat (upstairs ka)) with (Z.of_nat (4*P+8)).
 replace (Z.of_nat (4*P+8)) with (4*Z.of_nat P+8) by lia.
 rewrite Z0. exists (-(10*b+lift3 0*((lam2-1)*b+c))+15*q*(64-z*vL lam2 (kap2K ka) u)).
 rewrite Q. fold (mZ h) in E.
 unfold smallPart,highPart in E. unfold floorPart,variation.
 ring_simplify. ring_simplify in E. lia.
Qed.
Lemma budget_velocity ka d h : (6<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 exists z, 15*vL lam3 (kap3K ka) (budget3 ka (anchor ka d))=
  -(lam3-1)*variation ka d+z*mZ h.
Proof.
 intros K W. rewrite triple_factor by lia.
 set (a:=4^Z.of_nat (upperP ka)). set (u:=anchor ka d).
 destruct (paid_low ka d (d-1) (S h) ltac:(lia) W) as [b B].
 destruct (fee_mod ka (S h) ltac:(lia) W) as [c C]. fold u in B.
 fold (anchor ka d) in B. fold u in B. rewrite (p4_eq (S h)) in B,C. fold (mZ h) in B,C.
 assert (T:(S h<=upperP ka)%nat) by (unfold upperP,Pnx,PK;lia).
 destruct (pow4_div _ _ T) as [q Q]. fold a in Q. fold (mZ h) in Q.
 destruct (lift_zero a) as [z Z0].
 assert (R:15*vL lam2 (kap2K ka) u=
   -(lam2-1)*comp ka d (d-1)+mZ h*((lam2-1)*b+c)).
 { unfold vL. replace (15*((lam2-1)*u+kap2K ka)) with
     ((lam2-1)*(15*u)+15*kap2K ka) by ring. rewrite B,C. ring. }
 replace (lam3-1) with (weight3*(lam2-1)) by reflexivity.
 exists (weight3*(boost*((lam2-1)*b+c)+15*(lam2-1)*q*z*vL lam2 (kap2K ka) u)).
 rewrite Z0,Q. fold boost.
 replace (variation ka d) with (boost*comp ka d (d-1)) by (unfold variation,bump,lin3h16_e511_rem.comp;ring).
 unfold boost. generalize R. generalize (vL lam2 (kap2K ka) u). generalize (comp ka d (d-1)),(mZ h),(lift3 0),lam2,weight3.
 intros X M L l w V E.
 replace (15*(w*(10+(l-1)*(L+q*M*z))*V)) with
   (w*(10+(l-1)*L)*(15*V)+15*w*(l-1)*q*M*z*V) by ring.
 rewrite E. ring.
Qed.
Lemma initial_pair ka t h :
 (6<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 let a:=variation ka (2+2*t) in
 exists u v, 15*(skew ka-ageBase ka t)=floorPart ka+a+u*mZ h /\
 15*vL lam3 (kap3K ka) (ageBase ka t)= -(lam3-1)*a+v*mZ h.
Proof.
 intros K W. induction t as [|t IH].
 - destruct (budget_variation ka 2 h K W) as [u E].
   destruct (budget_velocity ka 2 h K W) as [v V].
   exists u,v. cbv zeta. unfold ageBase. rewrite exact_initial by exact K. exact (conj E V).
 - destruct IH as (u & v & E & V). exists (u-v),(lam3*v).
   cbv zeta. rewrite variation_shift. exact (tick_algebra _ _ _ _ _ _ _ _ _ E V).
Qed.
Lemma regular_pair ka t j h :
 (6<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 let a:=muL lam3^Z.of_nat j*variation ka (2+2*t) in
 exists u v, 15*(skew ka-ageValue ka t j)=floorPart ka+a+u*mZ h /\
 15*vL lam3 (kap3K ka) (ageValue ka t j)= -(lam3-1)*a+v*mZ h.
Proof.
 intros K W. induction j as [|j IH].
 - cbv zeta. change (muL lam3^Z.of_nat 0) with 1. rewrite Z.mul_1_l.
   exact (initial_pair ka t h K W).
 - destruct IH as (u & v & E & V).
   exists (u-4*v),(muL lam3*v). cbv zeta.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. rewrite <-Z.mul_assoc.
   exact (age_algebra _ _ _ _ _ _ _ _ _ E V).
Qed.
Theorem regular_residue_at ka t j h x :
 (6<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 15*Z.of_N x=ageSmall (2+2*t) j+p4 ka*ageHigh (2+2*t) j ->
 ageValue ka t j mod mZ h = (-3*Z.of_nat (upstairs ka)-9-Z.of_N x) mod mZ h.
Proof.
 intros K W X. destruct (regular_pair ka t j h K W) as (u & v & E & _).
 apply (cancel15 _ _ _ u). fold (skew ka).
 replace (15*(skew ka-Z.of_N x-ageValue ka t j)) with
    (15*(skew ka-ageValue ka t j)-15*Z.of_N x) by ring.
 rewrite E,X. unfold ageSmall,ageHigh,stretched,floorPart,variation. ring.
Qed.
End lin3e596_variation.
