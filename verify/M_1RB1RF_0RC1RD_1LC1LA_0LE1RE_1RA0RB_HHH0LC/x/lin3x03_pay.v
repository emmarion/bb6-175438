From L3 Require lin3e20_zone lin3e223_place lin3e35_hcr lin3e35_kap lin3e368_origin lin3e481_width lin3e493_match lin3e498_cross lin3e503_class lin3e503_high lin3e504_age lin3e508_dist lin3e510_size lin3e511_high lin3e511_price lin3e511_rem lin3e511_test lin3e511_top lin3e511_win lin3e83_law lin3e92_crossz lin3e93_sweep lin3e9_inv lin3h05_origin lin3h15_base lin3h15_e504_band lin3h15_e504_hist lin3h15_e506_prefix lin3h16_e511_rem lin3h16_e511_scale lin3s7_blk.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e508_dist lin3e510_size lin3e35_hcr lin3e511_top lin3e83_law lin3e92_crossz lin3e504_age lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e9_inv lin3e20_zone lin3e223_place lin3e481_width lin3e493_match lin3e511_rem lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e35_hcr lin3e498_cross lin3e511_win lin3e511_test lin3e511_price lin3e93_sweep lin3e511_high lin3e503_class lin3e503_high lin3h15_base lin3h15_e504_hist lin3h15_e504_band lin3h15_e506_prefix lin3h16_e511_scale lin3h16_e511_rem.
Local Open Scope Z_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Lemma small_upper ka d j : (spanT d<=ka)%nat -> (j<=S d)%nat ->
 let r:=widthR (spanT d) in let h:=(ka+r-1)%nat in
 exists x:N, 15*Z.of_N x=baseA d j+p4 ka*baseB d j /\
 4*Z.of_N x+4<p4 h /\ (x mod 256=128)%N /\ lin3s7_blk.okW (lin3s7_blk.lowW x h).
Proof.
 pose proof origin_range as OR_.
 intros K J r h. set (t:=spanT d) in *.
 assert (D:(18<=t)%nat) by (unfold t,spanT;lia).
 destruct (weight_shape d j) as [[a E] [b F]]. fold t in F.
 pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L.
 set (x:=256+640*Z.of_N (lK ka)+a*(87+30*p4 ka)).
 assert (A:15*x=baseA d j+p4 ka*baseB d j).
 { unfold baseA,baseB,x. rewrite E. ring_simplify. lia. }
 destruct (weight_bound d j J) as [B U]. fold t r in U.
 assert (V:640<=baseA d j /\ 32*baseA d j<=p4 r /\ 3200<=baseB d j /\ 32*baseB d j<=p4 r)
   by (unfold baseA,baseB;lia).
 pose proof (quad_pos ka).
 assert (X:Z.of_N (Z.to_N x)=x) by (rewrite Z2N.id by nia;reflexivity).
 exists (Z.to_N x). rewrite X. split;[exact A|]. split.
 - assert (M:p4 ka*p4 r=4*p4 h) by
     (rewrite <-quad_plus,<-quad_step;f_equal;unfold h,r,widthR;lia).
   clear - A H V M. nia.
 - apply (upper_credit _ t ka r (baseA d j));try lia.
   + unfold r,widthR. lia.
   + exact (room_t t ltac:(lia)).
   + exists (87*b+p4 (ka-t)*baseB d j).
     rewrite X,A. unfold baseA. rewrite F.
     replace (p4 ka) with (p4 t*p4 (ka-t)) by (rewrite <-quad_plus;f_equal;lia).
     ring.
   + intros [v N]. unfold baseA in N. lia.
   + exists (baseB d j). rewrite X. exact A.
Qed.
Lemma upper_room ka d : (spanT d<=ka)%nat ->
 let h:=(ka+widthR (spanT d)-1)%nat in let P:=upperP ka in
 (4<=h /\ 2*S h<=P0K ka /\ 2*h+h+2<=P)%nat /\
 (4*N.of_nat (2*P+1)+7<=4^N.of_nat h)%N.
Proof.
 pose proof origin_range as OR_.
 intros D h P. assert (K:(18<=ka)%nat) by (unfold spanT in *;lia).
 split.
 - pose proof (pK_big ka ltac:(lia)). unfold P,upperP,Pnx,PK,pK,h,widthR in *. lia.
 - pose proof (upper_level ka ltac:(lia)) as E. fold P in E.
   pose proof (quad_le (ka+5) h ltac:(unfold h,widthR;lia)) as V.
   rewrite quad_plus in V. change (p4 5) with 1024 in V.
   pose proof (quad_pos ka). rewrite <-(radix_Z h) in V. lia.
Qed.
Theorem upper_residue_price ka d j h x :
 (6<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 15*Z.of_N x=baseA d j+p4 ka*baseB d j ->
 aged ka j (due ka d) mod mZ h=
 (-3*Z.of_nat (upperP ka)-5-Z.of_N x) mod mZ h.
Proof.
 intros K W A. destruct (paid_low ka d j (S h) K W) as [z E].
 pose proof (upper_level ka ltac:(lia)) as L.
 rewrite (p4_eq (S h)) in E. fold (mZ h) in E.
 unfold fixedFee,comp in E. unfold baseA,baseB in A.
 apply (cancel15 _ _ _ (-z)).
 ring_simplify in E. ring_simplify in A. ring_simplify. nia.
Qed.
Theorem full_window ka d j :
 (spanT d<=ka)%nat -> (j<=S d)%nat ->
 let h:=(ka+widthR (spanT d)-1)%nat in
 highWindow ka h h (aged ka j (due ka d) mod mZ h).
Proof.
 pose proof origin_range as OR_.
 intros D J h.
 assert (K:(6<=ka)%nat) by (unfold spanT in *;lia).
 destruct (upper_room ka d D) as ((H & W & P) & G). fold h in H,W,P,G.
 destruct (small_upper ka d j D J) as (x & A & X & F & O). fold h in X,O.
 rewrite (upper_residue_price ka d j h x K W A).
 assert (B:(4*x+4<4^N.of_nat h)%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_add,N2Z.inj_mul,radix_Z. exact X. }
 split.
 - apply (landing_upper (upperP ka) h _ x ltac:(lia) G);try assumption.
   + rewrite mod_mZ_4. pose proof (N.div_mod x 256 ltac:(lia)) as L. rewrite F in L.
     unfold upperP,Pnx. clear - L. rewrite Z.mod_eq by lia.
     generalize (PK ka). intro n. lia.
   + exact (high_value ka h x K ltac:(lia) X).
   + clear - B. lia.
 - rewrite (high_debit ka h x X). exact (merge_upper _ h h x ltac:(lia) P G B F O).
Qed.
Theorem paid_age ka d j : (spanT d<=ka)%nat -> (j<=S d)%nat ->
 exact_high ka (aged ka j (due ka d)).
Proof.
 pose proof origin_range as OR_.
 intros D J. pose proof (full_window ka d j D J) as W.
 unfold spanT in D. refine (cert_full ka _ _ _ _ ltac:(lia) _ eq_refl W).
 apply aged_band;lia.
Qed.
Theorem line_payments ka : (18<=ka)%nat -> (irr=false -> 20<=ka)%nat -> paymentChecks ka.
Proof.
 intros K0 K1 d D. unfold first_date,lin3h05_origin.first_dateO in D.
 assert (L:(spanT d<=ka)%nat).
 { unfold spanT,lineOg. pose proof (Nat.Div0.mul_div_le (2*lin3e368_origin.origin irr+(ka-12)) 8). destruct irr;cbn [lin3e368_origin.origin] in *;lia. }
 split.
 - intros Q H. exact (proj1 (paid_age ka d (Q-d) L ltac:(lia))).
 - exact (proj2 (paid_age ka d (2*d+1-d) L ltac:(lia))).
Qed.
End Line.
Definition anyLevel (ka:nat) : Prop := True.
Theorem origin_payments ka : @paymentChecks true ka.
Proof.
 destruct (le_dec 18 ka) as [K|K];[apply line_payments;[exact K|discriminate]|].
 intros d D. exfalso. rewrite (@mature_first true ka ltac:(right;lia) ltac:(lia)) in D. lia.
Qed.
Theorem every_payments {LINE_:Line} ka : (6<=ka)%nat -> paymentChecks ka.
Proof.
 intro K. destruct LINE_ eqn:E;[exact (origin_payments ka)|].
 destruct (le_dec 20 ka) as [T|T];[exact (@line_payments false ka ltac:(lia) (fun _=>T))|].
 intros d D. exfalso. rewrite (@mature_first false ka (or_introl eq_refl) ltac:(lia)) in D. lia.
Qed.
