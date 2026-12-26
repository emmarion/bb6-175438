From L3 Require lin3e20_zone lin3e223_place lin3e224_cross lin3e27_geo lin3e35_hcr lin3e35_kap lin3e481_width lin3e507_bit lin3e508_bound lin3e508_dist lin3e510_size lin3e511_price lin3e512_cert lin3e512_spans lin3e557_words lin3e83_law lin3e92_crossz lin3e93_sweep lin3h15_base lin3h16_e507_bill lin3h16_e511_scale lin3h16_e512_guard lin3h16_e512_hit lin3h16_e512_size lin3h16_e512_words lin3h17_e595_gate lin3s7_blk.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e27_geo lin3e508_dist lin3e510_size lin3e35_hcr lin3e508_bound lin3e83_law lin3e92_crossz lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e20_zone lin3e223_place lin3e481_width lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e511_price lin3e507_bit lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e224_cross lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3s7_blk lin3e508_bound lin3e512_spans lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e512_cert lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e512_cert lin3e557_words lin3h15_base lin3e511_price lin3e507_bit lin3e224_cross lin3s7_blk lin3e508_bound lin3e512_spans lin3e20_zone lin3e223_place lin3e481_width lin3e93_sweep lin3h16_e507_bill lin3h16_e511_scale lin3h16_e512_hit lin3h16_e512_size lin3h16_e512_words lin3h16_e512_guard lin3h17_e595_gate.
Local Open Scope Z_scope.
Section Line.
Context {LINE_ : Line}.
Lemma wide_room t : (12<=t)%nat -> 240*Z.of_nat (8*t+96)<=p4 t.
Proof.
 intro H. induction H as [|t H IH].
 - change (p4 12) with 16777216. lia.
 - rewrite quad_step. lia.
Qed.
Definition spanV ka d := (7<=ka /\ spanT d<ka+7)%nat.
Local Notation weight_shape := (@lin3h16_e511_scale.weight_shape LINE_).
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Local Notation carry_room := (@lin3h16_e512_size.carry_room LINE_).
Local Notation carry_residue := (@lin3h16_e512_hit.carry_residue LINE_).
Local Notation carry_first := (@lin3h16_e512_words.carry_first LINE_).
Local Notation regular_accepts := (@lin3h17_e595_gate.regular_accepts LINE_).
Lemma carry_amount ka d : spanV ka d ->
 exists y:N, 15*Z.of_N y=carryA d+p4 ka*carryB d /\
 4*Z.of_nat (qHigh ka)+7<=Z.of_N y /\ 8*Z.of_N y<p4 (ka+height d).
Proof.
 unfold spanV,spanT. intro K. pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L.
 destruct (weight_shape d (S d)) as [[b E] _].
 set (x:=1279+3200*Z.of_N (lK ka)+(1+4*lam2)*b*(87+30*p4 ka)).
 assert (A:15*x=carryA d+p4 ka*carryB d).
 { unfold x,carryA,carryB,raised. rewrite E. ring_simplify. lia. }
 destruct (carry_room d) as (C & D & F & G).
 pose proof (quad_pos ka).
 pose proof (upper_level ka ltac:(lia)) as P.
 assert (B:4*Z.of_nat (qHigh ka)+7<=x) by (unfold qHigh;nia).
 exists (Z.to_N x). rewrite Z2N.id by lia. rewrite (quad_plus ka). repeat split;try assumption;nia.
Qed.
Lemma height_space ka d : spanV ka d ->
 (2*(ka+height d)<=P0K ka /\ 3*(ka+height d-1)+2<=qHigh ka)%nat.
Proof.
 unfold spanV,spanT. intro K. pose proof (pK_big ka ltac:(lia)).
 unfold qHigh,upperP,Pnx,PK,height,widthR,spanT,pK in *. lia.
Qed.
Lemma carry_words ka d y :
 spanV ka d ->
 15*Z.of_N y=carryA d+p4 ka*carryB d ->
 let h:=(ka+height d-1)%nat in let M:=(4^N.of_nat (S h))%N in
 let a:=(M-(2*y+2))%N in
 (8*y<M)%N ->
 ((y+1) mod 4=0)%N /\ (a mod 1024=256)%N /\
 okW (lowW (y+1) h) /\ okW (lowW a h) /\ okW (lowW (a-12) h).
Proof.
 intros K0 E h M a U.
 destruct (carry_first d) as [b0 D0]. destruct (carry_room d) as (C & L & _).
 pose proof origin_range as OR_. unfold spanV in K0.
 set (t:=Nat.min (spanT d) ka).
 assert (K:(t<=ka)%nat) by (unfold t;lia).
 assert (T:(7<=t /\ t<=height d)%nat) by (unfold height,widthR,t,spanT;lia).
 assert (V:240*Z.of_nat (height d)<=p4 t).
 { assert (T0:(12<=t /\ spanT d<=t+6)%nat) by (unfold t,spanT in *;lia).
   assert (HW:(height d<=8*t+96)%nat) by (unfold height,widthR;lia).
   pose proof (wide_room t (proj1 T0)). lia. }
 assert (D:carryA d=3185+p4 t*(p4 (spanT d-t)*b0)).
 { rewrite D0. replace (spanT d) with (t+(spanT d-t))%nat at 1 by (unfold t;lia). rewrite quad_plus. ring. }
 set (b:=p4 (spanT d-t)*b0) in *.
 assert (H:residue15 (y+1) ka (carryA d+15)).
 { exists (carryB d). rewrite N2Z.inj_add. lia. }
 assert (J:residue15 (y+1) t 3200).
 { apply (shrink15 _ t ka _ b K). replace (3200+p4 t*b) with (carryA d+15) by lia. exact H. }
 assert (R:((y+1) mod 4=0)%N).
 { destruct (early _ _ (keep15 _ 7 t _ ltac:(lia) J) (or_introl eq_refl)) as [[_ W]|[[X _]|[X _]]];try discriminate.
   pose proof (N.div_mod (y+1) 16384 ltac:(lia)). symmetry;apply (N.mod_unique _ _ (4096*((y+1)/16384)+2784));lia. }
 assert (M0:Z.of_N M=p4 ka*p4 (height d)).
 { unfold M. rewrite radix_Z,<-quad_plus. f_equal. unfold h;lia. }
 assert (AU:Z.of_N a=Z.of_N M-(2*Z.of_N y+2)).
 { unfold a. rewrite N2Z.inj_sub by lia. rewrite N2Z.inj_add,N2Z.inj_mul. reflexivity. }
 assert (X:residue15 a ka (-2*carryA d-30)).
 { exists (15*p4 (height d)-2*carryB d). rewrite AU,M0. ring_simplify. lia. }
 assert (Y:residue15 a t (-6400)).
 { apply (shrink15 _ t ka _ (-2*b) K).
   replace (-6400+p4 t*(-2*b)) with (-2*carryA d-30) by (rewrite D;ring). exact X. }
 assert (A:(a mod 1024=256)%N).
 { destruct (early _ _ (keep15 _ 7 t _ ltac:(lia) Y) (or_intror (or_introl eq_refl))) as [[X0 _]|[[_ W]|[X0 _]]];try discriminate.
   pose proof (N.div_mod a 16384 ltac:(lia)). symmetry;apply (N.mod_unique _ _ (16*(a/16384)+10));lia. }
 split;[exact R|]. split;[exact A|]. split.
 - apply (carry_credit _ t ka (height d) 3200 (carryA d+15));try unfold seed;try assumption;try lia.
   intros [v F]. unfold carryA in F. clear - F. lia.
 - split.
   + apply (carry_credit _ t ka (height d) (-6400) (-2*carryA d-30));try unfold seed;try assumption;try lia.
     intros [v F]. unfold carryA in F. clear - F. lia.
   + assert (B:(12<=a)%N) by (pose proof (N.div_mod a 1024 ltac:(lia));lia).
     apply (carry_credit _ t ka (height d) (-6580) (-2*carryA d-210));try unfold seed;try assumption;try lia.
     * destruct Y as [w W]. exists w. rewrite N2Z.inj_sub by exact B. change (Z.of_N 12) with 12. lia.
     * intros [v F]. unfold carryA in F. clear - F. lia.
     * destruct X as [w W]. exists w. rewrite N2Z.inj_sub by exact B. change (Z.of_N 12) with 12. lia.
Qed.
Theorem carry_accepts ka d : spanV ka d ->
 let h:=lin3h16_e512_guard.witness ka d in (2*S h<=P0K ka)%nat /\ accepts ka d h h 3=true.
Proof.
 intros K h. destruct (height_space ka d K) as [T J]. fold (lin3h16_e512_guard.witness ka d) h in J.
 destruct (carry_amount ka d K) as (y & E & L & U).
 assert (H:(4<=h)%nat) by (unfold h,lin3h16_e512_guard.witness,height,widthR;lia).
 assert (I:(S h=ka+height d)%nat) by (unfold h,lin3h16_e512_guard.witness,height,widthR;lia).
 assert (M:(8*y<4^N.of_nat (S h))%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z,I. exact U. }
 destruct (carry_words ka d y K E M) as (R & D & A & B & C).
 unfold spanV,spanT in K.
 assert (V:(2*S h<=P0K ka)%nat) by lia.
 split;[exact V|]. unfold accepts. rewrite (carry_residue ka d (S h) (Z.of_N y) ltac:(lia) V E),I.
 rewrite Z.mod_small by lia. rewrite N2Z.id.
 replace (Z.to_N (2*sizeZ ka+4)) with (N.of_nat (qHigh ka)) by
   (rewrite <-size_value by lia;unfold qHigh;lia).
 apply higher_prices;try assumption;try (clear - H J L;lia).
 apply N2Z.inj_le. rewrite radix_Z,N2Z.inj_add,!N2Z.inj_mul,nat_N_Z.
 rewrite <-I,quad_step in U. change (Z.of_N 8) with 8. change (Z.of_N 7) with 7. lia.
Qed.
Definition payWidth ka d :=
 if Nat.leb (ka+7) (spanT d) then fixedWidth ka else lin3h16_e512_guard.witness ka d.
Theorem all_payment ka d : (7<=ka)%nat ->
 let h:=payWidth ka d in (2*S h<=P0K ka)%nat /\ accepts ka d h h 3=true.
Proof.
 intros K. unfold payWidth. destruct (Nat.leb_spec (ka+7) (spanT d)) as [D|D].
 - split;[|exact (regular_accepts _ _ K D)].
   pose proof (pK_big ka ltac:(lia)). unfold fixedWidth,pK in *. lia.
 - exact (carry_accepts ka d (conj K D)).
Qed.
End Line.
Definition anyDate (ka d:nat) : Prop := True.
