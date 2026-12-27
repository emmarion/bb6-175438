(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From L3 Require Import e17_to_f74_low e184_to_e227_upper e235_to_e538_residue e246_to_i25_sizes e26_to_e485_digits e30_to_e40_chk e38_to_e772_index
 e39_to_w08_pow e481_to_e597_fixed e499_to_e512_hit e516_credit_to_credit e522_to_e567_amount e92_to_e509_factor.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e534_size.
Import lin3e508_dist lin3e510_size lin3e511_scale lin3e522_turn lin3e522_width lin3e516_credit lin3e514_deficit lin3e93_sweep.
Local Opaque lin3e38_k2.kap2K stretched.
Definition arc d j := ageWidth (d+2) j.
Definition crossAge d j := stretched d j+4*stretched (d+2) j.
Definition baseLo d j := 32285+87*crossAge d j.
Definition baseHi d j := 160000+30*crossAge d j.
Definition extent ka := (2*S (upstairs ka)+2)%nat.
Lemma pair_shape d j : (15|crossAge d j) /\ (p4 (spanT d)|crossAge d j).
Proof.
 destruct (stretched_shape d j) as [[a A] [b B]].
 destruct (stretched_shape (d+2) j) as [[c C] [f F]].
 unfold crossAge. split.
 - exists (a+4*c). rewrite A,C. ring.
 - exists (b+4*f*p4 16). rewrite B,F.
   replace (spanT (d+2)) with (spanT d+16)%nat by (unfold lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr;lia).
   rewrite quad_plus. ring.
Qed.
Lemma parts d j :
 32285<=baseLo d j /\ 32*baseLo d j<=p4 (arc d j) /\
 160000<=baseHi d j /\ 32*baseHi d j<=p4 (arc d j).
Proof.
 destruct (stretched_bound d j) as [B U].
 destruct (stretched_bound (d+2) j) as [C V].
 assert (T:p4 (ageWidth d j)<=p4 (arc d j))
   by (apply quad_le;unfold arc,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr;lia).
 assert (G:16777216<=p4 (arc d j)).
 { apply (quad_le 12 (arc d j) ltac:(unfold arc,ageWidth,reach_width,widthR;lia)). }
 fold (arc d j) in V. unfold baseLo,baseHi,crossAge. lia.
Qed.
End lin3e534_size.

Module lin3e555_credit.
Import lin3e35_kap lin3e511_scale lin3e510_size lin3e516_credit lin3e522_turn lin3e522_width lin3e508_dist lin3e35_hcr lin3s7_blk lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Definition creditWidth d := (18+8*d)%nat.
Lemma credit_room d j : (2<=d /\ j<=d)%nat ->
 240*Z.of_nat (ageWidth d j)<=p4 (creditWidth d).
Proof.
 intros J. pose proof (room_t (creditWidth d-1) ltac:(unfold creditWidth;lia)) as H.
 replace (creditWidth d) with (S (creditWidth d-1)) by (unfold creditWidth;lia).
 rewrite quad_step. unfold creditWidth,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr in *. lia.
Qed.
End lin3e555_credit.

Module lin3e563_width.
Import lin3e508_dist lin3e510_size lin3e511_scale lin3e522_width lin3e516_credit lin3e534_size lin3e93_sweep.
Local Opaque lin3e38_k2.kap2K lin3e522_turn.stretched lin3e229_hit.hitY.
Definition fitPrice ka t r w :=
 (12<=t<=ka /\ t<=r /\ r<=36*ka)%nat /\
 240*Z.of_nat r<=p4 t /\ (15|w) /\ (p4 t|w) /\
 32285<=32285+87*w /\ 32*(32285+87*w)<=p4 r /\
 160000<=160000+30*w /\ 32*(160000+30*w)<=p4 r.
End lin3e563_width.

Module lin3e575_fit.
Import lin3e35_kap lin3e508_dist lin3e35_hcr lin3e20_zone lin3e223_place lin3e511_price lin3e514_deficit Znumtheory lin3e510_spans lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e229_hit.hitY lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.lamT lin3e39_inst.kapT.
Definition size4 ka := (2*S (Pnx (upstairs ka))+2)%nat.
Definition frozenFit ka t r w :=
 (14<=t<=ka /\ t<=r /\ r<=100*ka)%nat /\
 240*Z.of_nat r<=p4 t /\ (15|w) /\ (p4 t|w) /\
 323285<=323285+87*w /\ 32*(323285+87*w)<=p4 r /\
 1600000<=1600000+30*w /\ 32*(1600000+30*w)<=p4 r.
Lemma amount4_fit ka t r w : (60<=ka)%nat -> frozenFit ka t r w ->
 exists y:N, 15*Z.of_N y=(323285+87*w)+p4 ka*(1600000+30*w) /\
 4*Z.of_nat (size4 ka)+7<=Z.of_N y /\ 8*Z.of_N y<p4 (ka+r).
Proof.
 intros K (_ & _ & [b E] & _ & C & D & F & G). pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L.
 set (x:=128219+320000*Z.of_N (lK ka)+b*(87+30*p4 ka)).
 assert (A:15*x=(323285+87*w)+p4 ka*(1600000+30*w)).
 { unfold x. rewrite E. ring_simplify. lia. }
 pose proof (quad_pos ka).
 pose proof (upper_level ka ltac:(lia)) as P.
 assert (B:4*Z.of_nat (size4 ka)+7<=x) by (unfold size4,upstairs,Pnx;nia).
 exists (Z.to_N x). rewrite Z2N.id by lia. rewrite (quad_plus ka). refine (conj A (conj B _)). clear - A C D F G H. nia.
Qed.
Lemma frozen_space ka t r w : (60<=ka)%nat -> frozenFit ka t r w ->
 let h:=(ka+r-1)%nat in
 (4<=h /\ 2*S h<=P0K ka /\ 2*h+h+2<=size4 ka /\ S h<=Pnx (upstairs ka))%nat /\
 8*Z.of_nat (size4 ka)+7<=p4 h.
Proof.
 intros K [(J & U & R) _]. pose proof (lK_Z ka ltac:(lia)) as D. rewrite <-p4_eq in D.
 pose proof (scale_bound ka ltac:(lia)) as X.
 intros h. split.
 - unfold size4,h,upstairs,upperP,Pnx,PK,P0K in *. lia.
 - assert (A:(ka+10<=h)%nat) by (unfold h;lia).
   pose proof (quad_le _ _ A) as B. rewrite quad_plus in B. change (p4 10) with 1048576 in B.
   pose proof (upper_level ka ltac:(lia)). pose proof (quad_pos ka).
   unfold size4,upstairs,Pnx. lia.
Qed.
End lin3e575_fit.

Module lin3e575_scale.
Import lin3e508_dist lin3e510_size lin3e511_scale lin3e522_width lin3e516_credit Znumtheory lin3e538_size lin3e567_size lin3e575_fit lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e522_turn.stretched lin3e229_hit.hitY lin3e252_amount.budget4 lin3e252_range.lift4 lin3e39_inst.lam3
 lin3e39_inst.kap3K lin3e252_poly.weight4 lin3e39_inst.lamT lin3e39_inst.kapT.
Definition crossing4 d b j :=
 walkScale d b j+4*walkScale (d+4) (b+2) j.
Definition span4 d b j := (walkWidth (d+4) (b+2) j+4)%nat.
Lemma crossing_shape d b j :
 (15|crossing4 d b j) /\ (p4 (localSpan d)|crossing4 d b j).
Proof.
 destruct (walk_shape d b j) as [A B]. destruct (walk_shape (d+4) (b+2) j) as [C D].
 unfold crossing4. split;apply Z.divide_add_r;try assumption;apply Z.divide_mul_r;try assumption.
 eapply Z.divide_trans;[|exact D]. unfold localSpan.
 replace (16+8*(d+4))%nat with (16+8*d+32)%nat by lia.
 rewrite (quad_plus _ 32). apply Z.divide_factor_l.
Qed.
Lemma crossing_size d b j :
 1<=crossing4 d b j /\
 32*(323285+87*crossing4 d b j)<=p4 (span4 d b j) /\
 32*(1600000+30*crossing4 d b j)<=p4 (span4 d b j).
Proof.
 destruct (walk_size d b j) as [L U]. destruct (walk_size (d+4) (b+2) j) as [A B].
 pose proof (quad_le (walkWidth d b j) (walkWidth (d+4) (b+2) j)
   ltac:(unfold walkWidth,width4,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr;lia)) as C.
 pose proof (quad_le 12 (walkWidth (d+4) (b+2) j) ltac:(unfold walkWidth,width4;lia)) as E.
 change (p4 12) with 16777216 in E.
 unfold crossing4,span4. rewrite quad_plus. change (p4 4) with 256. lia.
Qed.
Lemma fit_crossing k d b j :
 (60<=k -> 8<=d -> b<=d -> 4*j<=d -> localSpan d<k+14 ->
 frozenFit k (localSpan d-14) (span4 d b j) (crossing4 d b j))%nat.
Proof.
 intros K D B J T. pose proof (crossing_size d b j) as (L & A & C).
 destruct (crossing_shape d b j) as [M [v V]].
 set (t:=(localSpan d-14)%nat).
 split.
 - unfold span4,walkWidth,width4,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,t,localSpan in *;lia.
 - split.
   + pose proof (room_t (t-3) ltac:(unfold t,localSpan;lia)).
     replace t with (S (S (S (t-3)))) at 1 by (unfold t,localSpan;lia). rewrite !quad_step.
     unfold span4,walkWidth,width4,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,t,localSpan in *;lia.
   + split;[exact M|]. split;[|lia].
     exists (v*p4 14). rewrite V.
     replace (localSpan d) with (t+14)%nat at 1 by (unfold t,localSpan;lia).
     rewrite quad_plus. ring.
Qed.
End lin3e575_scale.

Module lin3e575_words.
Import lin3e508_dist lin3e481_width lin3s7_blk lin3e508_bound Znumtheory lin3e575_credit lin3e575_fit lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e229_hit.hitY lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.lamT lin3e39_inst.kapT.
Lemma frozen_words ka t r w y :
 frozenFit ka t r w ->
 15*Z.of_N y=(323285+87*w)+p4 ka*(1600000+30*w) ->
 let h:=(ka+r-1)%nat in let M:=(4^N.of_nat (S h))%N in
 let a:=(M-(2*y+2))%N in
 (8*y<M)%N ->
 ((y+1) mod 64=28)%N /\ (a mod 4=0)%N /\
 okW (lowW (y+5) h) /\ okW (lowW a h) /\ okW (lowW (a-4) h).
Proof.
 intros ((T & J0 & _) & V & [u Eq] & [q Q] & C & L & _) E h M a U.
 assert (K:(t<=ka)%nat) by lia.
 set (b:=87*q).
 assert (D:323285+87*w=323285+p4 t*b) by (unfold b;rewrite Q;ring).
 assert (H:residue15 (y+5) ka ((323285+87*w)+75)).
 { exists ((1600000+30*w)). rewrite N2Z.inj_add. lia. }
 assert (J:residue15 (y+5) t 323360).
 { apply (shrink15 _ t ka _ b K). replace (323360+p4 t*b) with ((323285+87*w)+75) by lia. exact H. }
 assert (R:((y+1) mod 64=28)%N).
 { destruct (initial4 _ _ (keep15 _ 11 t _ ltac:(lia) J) (or_introl eq_refl)) as [[_ W]|[[X _]|[X _]]];try discriminate.
   pose proof (N.div_mod (y+5) 4194304 ltac:(lia)). symmetry;apply (N.mod_unique _ _ (65536*((y+5)/4194304)+44027));(clear - H0 W h;lia). }
 assert (M0:Z.of_N M=p4 ka*p4 (r)).
 { unfold M. rewrite radix_Z,<-quad_plus. f_equal. unfold h;(clear - J0 R T h;lia). }
 assert (AU:Z.of_N a=Z.of_N M-(2*Z.of_N y+2)).
 { unfold a. rewrite N2Z.inj_sub by lia. rewrite N2Z.inj_add,N2Z.inj_mul. reflexivity. }
 assert (X:residue15 a ka (-2*(323285+87*w)-30)).
 { exists (15*p4 (r)-2*(1600000+30*w)). rewrite AU,M0. ring_simplify. clear - AU E Eq M M0 Q R a h;lia. }
 assert (Y:residue15 a t (-646600)).
 { apply (shrink15 _ t ka _ (-2*b) K).
   replace (-646600+p4 t*(-2*b)) with (-2*(323285+87*w)-30) by (rewrite D;ring). exact X. }
 assert (A:(a mod 4=0 /\ 4<=a)%N).
 { destruct (initial4 _ _ (keep15 _ 11 t _ ltac:(lia) Y) (or_intror (or_introl eq_refl))) as [[X0 _]|[[_ W]|[X0 _]]];try discriminate.
   pose proof (N.div_mod a 4194304 ltac:(clear;lia)). split;[|(clear - AU H0 J0 M R T U W a h;lia)]. symmetry;apply (N.mod_unique _ _ (1048576*(a/4194304)+688274));(clear - H0 M R W a h;lia). }
 split;[exact R|]. destruct A as [A B]. split;[exact A|]. split.
 - apply (credit4 _ t ka (r) 323360 ((323285+87*w)+75));try unfold origin4;try assumption;try lia.
   intros [v F]. rewrite Eq in F. clear - F. lia.
 - split.
   + apply (credit4 _ t ka (r) (-646600) (-2*(323285+87*w)-30));try unfold origin4;try assumption;try lia.
     intros [v F]. rewrite Eq in F. clear - F. lia.
   + apply (credit4 _ t ka (r) (-646660) (-2*(323285+87*w)-90));try unfold origin4;try assumption;try lia.
     * destruct Y as [q0 W]. exists q0. rewrite N2Z.inj_sub by exact B. change (Z.of_N 4) with 4. clear - B W a h;lia.
     * intros [v F]. rewrite Eq in F. clear - F. lia.
     * destruct X as [q0 W]. exists q0. rewrite N2Z.inj_sub by exact B. change (Z.of_N 4) with 4. clear - B W a h;lia.
Qed.
End lin3e575_words.
