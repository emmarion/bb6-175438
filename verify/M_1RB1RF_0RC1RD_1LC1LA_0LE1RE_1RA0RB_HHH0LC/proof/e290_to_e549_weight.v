(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c0_to_c0_closure d31_to_e16_pi e17_to_f74_low e184_to_e227_upper e229_to_e302_slope e229_to_e549_four e232_to_e493_land
 e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk e39_to_e365_tight e39_to_e523_paid e39_to_w08_pow m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e290_advance.
Import lin3e39_link lin3e41_cyc lin3e257_exit lin3e257_budget lin3e259_origin lin3e257_div lin3e39_inst lin3e257_measured lin3e237_cycle
 lin3e237_affine lin3e237_amount lin3e223_place.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e27_geo.lam2 lin3e38_k2.kap2K upperP lin3e9_unit.KR lin3e227_upper.tollL lin3e27_merge.OGc lin3e27_merge.PEc lin3e237_value.pc3
 lin3e27_law.CD lin3e16_child.FF g3G rdG.
Lemma give_exact ka x : exists a, 15*(a-6)=give3 ka x.
Proof.
 unfold give3,EXG,Psi15G. cbv zeta.
 destruct (divisors (upperP ka)) as (b & c & B & C). rewrite B,C.
 match goal with
 | |- exists a, _ = 15*b-30*?f*?y+15*?w+15*c =>
    exists (6+b-2*f*y+w+c);ring
 end.
Qed.
Local Opaque give3 next3 lam3 kap3K Sh0G phiG lin3e35_kap.PK lin3e20_zone.Pnx.
Local Transparent upperP lin3e237_value.pc3 lin3e227_upper.tollL.
Theorem next_counter ka v e rs G u :
 linked0 (lowD ka v) e rs G u ->
 budget3 ka (last rs 0)=scG lam3 (kap3K ka) u.
Proof.
 intros (S0 & I0 & _).
 set (x:=last rs 0) in *.
 destruct (give_exact ka x) as [a E].
 change (lin3e237_affine.synced ka x (Z.of_N G)) in S0.
 change (15*u=signed3 ka x (Z.of_N G)) in I0.
 pose proof (signed_step ka x (Z.of_N G) a u S0 I0 E) as T.
 change (15*(a-2)+cost3 ka (next3 ka x)=15*(lam3*u+kap3K ka)) in T.
 unfold budget3,scG. apply exact_quotient;[lia|]. clear - E T. lia.
Qed.
Lemma zero_link d e rs G u :
 betweenD d e (rs,G,None,None) u ->
 rs<>[] /\ linked0 d e rs G u.
Proof.
 intros (xs & Y & H & N & L & V).
 destruct V as [E|(a & _ & _ & [E|(b & _ & _ & [E|(c & _ & _ & E)])])].
 - injection E as -> ->. exact (conj N L).
 - unfold plS in E. discriminate.
 - unfold mgS in E. discriminate.
 - unfold plS in E. discriminate.
Qed.
End lin3e290_advance.

Module lin3e302_pure.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e19_cert lin3e27_geo lin3e39_link lin3e39_inst lin3e39_sz lin3e41_tow lin3e259_origin
 lin3e227_upper lin3e16_child lin3e302_slope lin3e237_value lin3e27_merge lin3e27_law lin3m2_ahalf.
Definition multiplier l A F := spread l*slope l A F.
Local Opaque lamNext EXG phiG tauG kapN slope spread.
Lemma link_pure l k K U A O E Z0 C D F p J V B Lf x G u :
 let X:=EXG l k K U A O E D F p in let Y:=phiG l k K U A O E Z0 C D F J V B in
 let N:=kapN l k K U O E Z0 C p J V B Lf in
 F=3*Lf+1 ->
 Sh0G l k K U A O E D F p x G -> 15*u=15*G+Y x ->
 lamNext l*vL (lamNext l) N u=multiplier l A F*vL l k x.
Proof.
 intros X Y N T S0 R.
 pose proof (hkapG l k K U A O E Z0 C D F p J V B Lf T) as H.
 unfold Y in R. rewrite phiG_aff in R.
 pose proof (cancel (lamNext l) (tauG l k) G u x (X 0) (X 1-X 0) (Y 0) (Y 1-Y 0) N
    (slope l A F) S0 R H (difference l k K U A O E Z0 C D F p J V B)) as W.
 rewrite shift_const in W. rewrite W. unfold multiplier. ring.
Qed.
Definition factor P l :=
 multiplier l (128*4^Z.of_nat P) (4^Z.of_nat (2*P+5)).
Local Opaque KR PEc OGc CD.
Theorem link_weight d e rs G u :
 linked0 d e rs G u ->
 let l:=dlam d in let k:=dkap d in let P:=dP d in
 lamNext l*vL (lamNext l) (kapLv l k P) u=
    factor P l*vL l k (last rs 0).
Proof.
 intros [B [R _]] l k P.
 pose proof (link_pure l k (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
  (psi (FE (2*S P+2) tE) 0) (Z.of_nat (cOv (2*S P+2))) (CD P) (FF (pc3 P))
  (Z.of_nat (pc3 P)) (phi3 P 0) (final3 P) (Z.of_nat (debc (pc3 P))+U16' P)
  (Z.of_N (LpN (2*P+4))) (last rs 0) (Z.of_N G) u (FF_LfG P) B R) as H.
 unfold factor. replace (2*P+5)%nat with (pc3 P+2)%nat by (unfold pc3;lia).
 exact H.
Qed.
End lin3e302_pure.

Module lin3e302_positive.
Import lin3e27_geo lin3e302_slope lin3e302_pure.
Lemma large_difference l A :
 2<=l -> 128<=A ->
 let m:=muL l in
 A*m^2<=A*(l*m^3)-(A+1+4*l)*m^2.
Proof.
 intros L B m.
 assert (Y:5<=m) by (unfold m,muL;lia).
 assert (T:A<=A*(l*m)-(A+1+4*l)).
 { assert (5*l<=l*m) by nia. nia. }
 pose proof (Z.mul_le_mono_nonneg_r _ _ (m^2) ltac:(nia) T).
 replace (A*(l*m^3)-(A+1+4*l)*m^2) with
    ((A*(l*m)-(A+1+4*l))*m^2) by ring. assumption.
Qed.
Lemma slope_pos l A F :
 2<=l -> 128<=A -> 1<=F -> 0<slope l A F.
Proof.
 intros L U V. pose proof (large_difference _ _ L U) as H.
 pose proof (lamNext_ge l L) as T.
 unfold slope. set (m:=muL l) in *. set (b:=l*m^3) in *.
 set (c:=(A+1+4*l)*m^2) in *. set (N:=lamNext l) in *.
 assert (M:5<=m) by (unfold m,muL;lia).
 assert (Hb:0<b) by (unfold b;apply Z.mul_pos_pos;[lia|apply Z.pow_pos_nonneg;lia]).
 assert (Hc:0<c) by (unfold c;apply Z.mul_pos_pos;nia).
 assert (E:N<=(N-1)*2*F) by nia.
 assert (X:0<=A*m^2) by (apply Z.mul_nonneg_nonneg;nia).
 assert (Bound:N*(A*m^2)<=(N-1)*2*F*(A*b-c)).
 { apply Z.mul_le_mono_nonneg;lia. }
 nia.
Qed.
Lemma factor_pos P l : 2<=l -> 0<factor P l.
Proof.
 intro L. unfold factor,multiplier. apply Z.mul_pos_pos.
 - unfold spread,muL. apply Z.mul_pos_pos;nia.
 - apply slope_pos;[exact L| |].
   + pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)). lia.
   + pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (2*P+5)) ltac:(lia) ltac:(lia)). lia.
Qed.
End lin3e302_positive.

Module lin3e302_rise.
Import lin3e38_up lin3e27_geo lin3e39_link lin3e39_cyc lin3e39_inst lin3e41_tow lin3e229_last lin3e257_exit lin3e302_pure lin3e290_advance
 lin3e257_forget lin3e257_budget.
Definition upward P l n V :=
 factor P l * muL l^Z.of_nat (n-1)*V /
 (lamNext l * l^Z.of_nat n).
Lemma geometry l k r rs :
 rs<>[] -> GeoL l k rs -> r=l*hd 0 rs+k ->
 l^Z.of_nat (length rs)*vL l k (last rs 0)=
 muL l^Z.of_nat (length rs-1)*vL l k r.
Proof.
 destruct rs as [|a rs];[congruence|]. intros _ H ->.
 change (hd 0 (a::rs)) with a. change (l*a+k) with (scG l k a). rewrite vL_scG.
 cbn [length]. replace (S (length rs)-1)%nat with (length rs) by lia. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 rewrite <-Z.mul_assoc,geo_last by exact H. ring.
Qed.
Local Opaque factor kapLv vL muL lamNext.
Theorem first_weight d e s r u :
 LvD d -> ChD d e -> InvLd d s -> Firstd d r (rsOf s) ->
 betweenD d e s u -> phaseR (brief s)=0%nat ->
 vL (dlam e) (dkap e) u=upward (dP d) (dlam d) (length (rsOf s)) (vL (dlam d) (dkap d) r).
Proof.
 destruct s as [[[rs G] [g|]] [gf|]];try solve [intros _ _ _ _ _ H;discriminate].
 intros D [_ [L [C _]]] H F B _.
 destruct (zero_link d e rs G u B) as [Ne T].
 pose proof (link_weight d e rs G u T) as A. cbv zeta in A.
 pose proof (proj1 (proj2 D)) as Pos.
 pose proof (geometry (dlam d) (dkap d) r rs Ne (proj1 (proj2 (proj2 (proj1 H))))
   (lin3e39_cyc.first_hd _ _ _ _ _ r rs Ne F)) as Law.
 rewrite L,C,<-kapLv_unf.
 change (rsOf (rs,G,None,None)) with rs.
 symmetry. unfold upward. apply exact_quotient.
 - pose proof (lamNext_ge _ Pos). pose proof (Z.pow_pos_nonneg (dlam d) (Z.of_nat (length rs)) ltac:(lia) ltac:(lia)). nia.
 - rewrite (Z.mul_comm (lamNext _) (_^_)). rewrite <-Z.mul_assoc,A.
   rewrite Z.mul_assoc. rewrite (Z.mul_comm (_^_) (factor _ _)),<-Z.mul_assoc,Law. ring.
Qed.
End lin3e302_rise.

Module lin3e305_poly.
Import lin3e27_geo lin3e302_slope lin3e302_pure lin3e302_positive.
Lemma broad_slope l A F :
 2<=l -> 128<=A -> 1<=F ->
 slope l A F <= 4*F*lamNext l*(A*(l*muL l^3)).
Proof.
 intros L U V. pose proof (large_difference _ _ L U) as H.
 pose proof (lamNext_ge l L) as T.
 unfold slope. set (m:=muL l) in *. set (b:=l*m^3) in *.
 set (c:=(A+1+4*l)*m^2) in *. set (N:=lamNext l) in *.
 assert (M:5<=m) by (unfold m,muL;lia).
 assert (Hb:0<b) by (unfold b;apply Z.mul_pos_pos;[lia|apply Z.pow_pos_nonneg;lia]).
 assert (Hc:0<c) by (unfold c;apply Z.mul_pos_pos;(first [clear - H L M U m; nia | clear - M m; nia | nia])).
 assert (D:N*(4*m-A*m^2)<=0) by (apply Z.mul_nonneg_nonpos;nia).
 assert (B:b+c<=2*(A*b)) by nia.
 assert (G:0<=A*b-c) by nia.
 assert (E:(N-1)*2*F*(A*b-c)<=2*F*N*(A*b)) by (apply Z.mul_le_mono_nonneg;(first [clear - B G Hb Hc L M N T U V b c m; nia | clear - M N T V m; nia | clear - B Hb Hc L M N U V b c m; nia | clear - G b c; nia | clear - Hc b c; nia | nia])).
 assert (W:2*(A*b)<=2*F*N*(A*b)).
 { apply Z.mul_le_mono_nonneg_r;(first [clear - B G H Hb Hc L M N T U V b c m; nia | clear - B G Hb Hc L M U b c m; nia | clear - B H Hb Hc L M N T U V b c m; nia | nia]). }
 lia.
Qed.
Lemma spread_size l : 2<=l -> 0<=spread l<=32*l^3.
Proof.
 intro L. unfold spread,muL. split.
 - apply Z.mul_nonneg_nonneg;nia.
 - replace (32*l^3) with (4*l*8*l^2) by ring.
   eapply Z.le_trans with (5*l*(5*l^2)).
   + apply Z.mul_le_mono_nonneg;nia.
   + assert (0<=l^3) by (apply Z.pow_nonneg;lia). nia.
Qed.
Local Opaque slope spread.
Lemma multiplier_bound l x :
 2<=l -> 1<=x ->
 multiplier l (128*x) (1024*x^2) <= 2^30*x^3*l^3*lamNext l^2.
Proof.
 intros L X. unfold multiplier.
 pose proof (broad_slope l (128*x) (1024*x^2) L ltac:(lia) ltac:(nia)) as B.
 pose proof (spread_size l L) as [C U].
 pose proof (lamNext_ge l L) as K.
 assert (A:0<4*(1024*x^2)*lamNext l*(128*x*(l*muL l^3))).
 { repeat match goal with |- 0<_*_=>apply Z.mul_pos_pos | |- 0<_^_=>apply Z.pow_pos_nonneg end;unfold muL;lia. }
 eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[exact C|exact B]|].
 eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_r;[apply Z.lt_le_incl;exact A|exact U]|].
 replace (32*l^3*(4*(1024*x^2)*lamNext l*(128*x*(l*muL l^3)))) with
   (2^24*x^3*l^3*lamNext l*(l*muL l^3)) by ring.
 replace (2^30*x^3*l^3*lamNext l^2) with
   (2^24*x^3*l^3*lamNext l*(64*lamNext l)) by ring.
 apply Z.mul_le_mono_nonneg_l.
 - repeat match goal with |- 0<=_*_=>apply Z.mul_nonneg_nonneg | |- 0<=_^_=>apply Z.pow_nonneg end;lia.
 - unfold lamNext. set (m:=muL l).
   replace (64*(l*m)^2) with (l*m^2*(64*l)) by ring.
   replace (l*m^3) with (l*m^2*m) by ring.
   apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;nia|unfold m,muL;lia].
Qed.
Local Opaque multiplier lamNext.
Lemma factor_bound P l : 2<=l ->
 factor P l <= 2^30*(4^Z.of_nat P)^3*l^3*lamNext l^2.
Proof.
 intro L. unfold factor.
 replace (4^Z.of_nat (2*P+5)) with (1024*(4^Z.of_nat P)^2).
 - apply multiplier_bound;[exact L|apply (Z.pow_le_mono_r 4 0);lia].
 - rewrite <-Z.pow_mul_r by lia. change 1024 with (4^5).
   rewrite <-Z.pow_add_r by lia. f_equal. lia.
Qed.
End lin3e305_poly.

Module lin3e305_weight.
Import lin3e27_geo lin3e302_pure lin3e302_positive lin3e302_rise lin3e305_poly.
Lemma mu_growth l n : 2<=l ->
 muL l^Z.of_nat n<=2^(2*Z.of_nat n)*l^Z.of_nat n.
Proof.
 intro L. rewrite Z.pow_mul_r,<-Z.pow_mul_l by lia.
 apply Z.pow_le_mono_l;unfold muL;lia.
Qed.
Lemma prev_marker l n : 2<=l -> (0<n)%nat ->
 muL l^Z.of_nat (n-1)*l<=2^(2*Z.of_nat n)*l^Z.of_nat n.
Proof.
 intros L K. eapply Z.le_trans;[|apply mu_growth;assumption].
 replace (muL l^Z.of_nat n) with (muL l^Z.of_nat (n-1)*muL l).
 - apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg|];unfold muL;lia.
 - replace (Z.of_nat n) with (Z.succ (Z.of_nat (n-1))) by lia.
   rewrite Z.pow_succ_r by lia. ring.
Qed.
Local Opaque factor lamNext.
Lemma weight_bound P l n V :
 2<=l -> (0<n)%nat -> 0<=V ->
 let x:=4^Z.of_nat P in let L:=lamNext l in
 upward P l n V*l<=2^30*x^3*l^3*L*2^(2*Z.of_nat n)*V.
Proof.
 intros H N U x L. pose proof (lamNext_ge l H) as A. fold L in A.
 assert (Q:0<L*l^Z.of_nat n) by (apply Z.mul_pos_pos;[lia|apply Z.pow_pos_nonneg;lia]).
 apply (proj2 (Z.mul_le_mono_pos_l _ _ _ Q)).
 rewrite Z.mul_assoc.
 assert (F:L*l^Z.of_nat n*upward P l n V<=factor P l*muL l^Z.of_nat (n-1)*V).
 { unfold upward. apply Z.mul_div_le;exact Q. }
 eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_r;[lia|exact F]|].
 replace (factor P l*muL l^Z.of_nat (n-1)*V*l) with
   (factor P l*(muL l^Z.of_nat (n-1)*l)*V) by ring.
 replace (L*l^Z.of_nat n*(2^30*x^3*l^3*L*2^(2*Z.of_nat n)*V)) with
   (2^30*x^3*l^3*L^2*(2^(2*Z.of_nat n)*l^Z.of_nat n)*V) by ring.
 apply Z.mul_le_mono_nonneg_r;[assumption|]. apply Z.mul_le_mono_nonneg.
 - pose proof (factor_pos P l H);lia.
 - exact (factor_bound P l H).
 - apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;unfold muL|];lia.
 - exact (prev_marker l n H N).
Qed.
End lin3e305_weight.

Module lin3e549_weight.
Import lin3e41_tow lin3e39_sz lin3e237_value lin3e259_origin lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e19_cert lin3e27_geo lin3e39_link
 lin3e39_inst lin3e27_merge lin3e302_pure lin3e27_law lin3e16_child lin3e227_upper lin3m2_ahalf.
Definition nextCore d := T4G (dlam d) (dkap d).
Definition upMass d := vL (lamNext (dlam d)) (kapLv (dlam d) (dkap d) (dP d)).
Local Opaque KR PEc OGc CD.
Lemma pass_mass d x G u :
 2<=dlam d ->
 15*G=income d x+60 ->
 15*u=15*G+linkPhi d (nextCore d x) ->
 upMass d u=factor (dP d) (dlam d)*vL (dlam d) (dkap d) x.
Proof.
 intros D B R. set (l:=dlam d) in *. set (k:=dkap d) in *. set (P:=dP d).
 assert (I:15*(G+2-6)=income d x) by lia.
 pose proof (sh0G_next l k (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
  (CD P) (FF (pc3 P)) (Z.of_nat (pc3 P)) x (G+2) I) as E.
 replace (G+2-2) with (G) in E by ring.
 unfold nextCore,linkPhi in R. cbv zeta in R. fold P l k in R.
 pose proof (link_pure l k (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
  (psi (FE (2*S P+2) tE) 0) (Z.of_nat (cOv (2*S P+2))) (CD P) (FF (pc3 P))
  (Z.of_nat (pc3 P)) (phi3 P 0) (final3 P) (Z.of_nat (debc (pc3 P))+U16' P)
  (Z.of_N (LpN (2*P+4))) (T4G l k x) (G) u (FF_LfG P) E R) as H.
 rewrite vL_T4G in H.
 apply (Z.mul_reg_l _ _ (lamNext l));[pose proof (lamNext_ge l D);lia|].
 rewrite (Z.mul_comm (factor _ _)),Z.mul_assoc.
 rewrite (Z.mul_comm (_ * _) (factor _ _)).
 unfold factor,upMass. fold P l k. replace (2*P+5)%nat with (pc3 P+2)%nat by (unfold pc3;lia).
 exact H.
Qed.
End lin3e549_weight.
