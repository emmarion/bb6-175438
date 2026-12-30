(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import c4_to_e30_gen d0_to_e18_cycle e0_to_e0_fastphi e15_to_e17_bval e19_to_e29_pass e22_aend_to_aend e28_to_e28_merge e35_to_e702_origin
 e37_to_e127_toti e508_to_e510_size e83_to_e105_model e89_to_e493_accept e9_to_e16_pi r2_to_r6_sym.
From L3 Require lin3z09_word lin3e19_cert.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e511_test.
Import Individual62 lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_inv lin3e15_cross lin3e28_cert lin3e22_climb lin3e28_merge.
(* A number x with the last digits w, read behind one more digit pD. *)
Lemma split_end w x h :
 (length w<h)%nat -> NF w -> x<4^N.of_nat h -> x mod 4^N.of_nat (S (length w))=Tv w -> okW (lowW x h) ->
 exists u, lowW x h=(pD::u)++w /\ NF u /\ okW (u++w) /\ Tv ((pD::u)++w)=x.
Proof.
 intros H F B R O. destruct h as [|h];[lia|]. set (u:=lowW (x/4^N.of_nat (length w)) (h-length w)).
 assert (E:lowW x h=u++w).
 { replace h with (h-length w+length w)%nat at 1 by (clear - H;lia). rewrite lowW_app,(lowW_mod x (length w)),R,lowW_Tv by exact F. reflexivity. }
 assert (T:lowW x (S h)=(pD::u)++w) by (cbn [lowW];rewrite N.div_small by exact B;rewrite E;reflexivity).
 exists u. split;[exact T|]. split;[apply NF_lowW|]. split;[rewrite T in O;exact (proj1 O)|].
 rewrite <-T. apply lin3e19_can.low_exact.
 - rewrite <-(lin3e19_cert.mod4_low x (length w)),R. apply Tv_mod4.
 - rewrite Nat2N.inj_succ,N.pow_succ_r'. clear - B;lia.
Qed.
Lemma swap_read w t x y h : NF w -> NF t -> length t=S (length w) ->
 slack_le (okGS w) (okGS t) -> y+4*Tv w=4*x+Tv t ->
 (length w<=h)%nat -> x mod 4^N.of_nat (S (length w))=Tv w -> okW (lowW x h) ->
 okW (lowW y (S h)).
Proof.
 intros Fw Ft L D E H M O. rewrite <-Nat.add_1_r.
 refine (scale_suffix (length w) 1 h x y (Tv w) (Tv t) H M E _ _ O).
 - rewrite Nat.add_1_r,<-L. pose proof (Tv_bnd t);lia.
 - rewrite Nat.add_1_r,<-L,!lowW_Tv by assumption. exact D.
Qed.
End lin3e511_test.

Module lin3e511_win.
Import Individual62 lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e15_cross lin3e15_ucls lin3e15_inst lin3e35_wok lin3e511_test.
(* Replacing the suffix v by w preserves at least its scale and slack.
   The leading D adds three times the scale of the original suffix
   and its prefix, enough for the entire register. *)
Lemma paid_swap u v w P h : NF u -> okW (u++v) -> length (pD::u++v)=h ->
  4*N.of_nat (2*P+1)+7<=4^N.of_nat h -> slack_le (okGS v) (okGS w) ->
  exists l s, okGS ((pD::u)++w)=Some (l,s) /\ N.of_nat (P-h)<=s.
Proof.
  intros F O L B S. destruct (okGS_complete _ (okW_okG _ O)) as (l & s & E).
  pose proof (slack_prefix _ _ _ F S) as T. rewrite E in T.
  destruct (okGS (u++w)) as [[m t]|] eqn:M; [|contradiction].
  destruct T as [Scale _]. eexists _,_. split; [exact (okGS_D _ _ _ M)|].
  rewrite (okGS_len _ _ _ E) in Scale. cbn [length] in L.
  rewrite <- L, pow4_Lp in B. clear - B Scale. lia.
Qed.
Lemma landing_suffix cl v P h c x : ub cl=3 -> map unfz (uvi cl)=v -> NF v ->
  slack_le (okGS v) (okGS (uvi cl)) -> slack_le (okGS v) (okGS (uvo cl)) ->
  (length v<h<=P)%nat -> 4*N.of_nat (2*P+1)+7<=4^N.of_nat h -> (c mod 4=3)%Z ->
  Z.to_N ((AP P+uD cl-(c-3)) mod mZ h)=x ->
  x<4^N.of_nat h -> x mod 4^N.of_nat (S (length v))=Tv v -> okW (lowW x h) ->
  WokG (AP P) cl P h c=true.
Proof.
  intros U V N I D H B C Y X M O.
  destruct (split_end _ x h (proj1 H) N X M O) as (u & E & F & A & T).
  assert (L:length ((pD::u)++v)=h) by (rewrite <-E; apply lowW_length).
  destruct (paid_swap u v _ P h F A L B I) as (l & s & J & S).
  destruct (paid_swap u v _ P h F A L B D) as (m & t & K & R).
  refine (accept_word cl P h c (pD::u) l s m t (proj2 H) _ _ _ _ J K S R).
  - rewrite U. exact C.
  - rewrite C, Y, V. exact (eq_sym T).
  - rewrite V, <- E. apply NF_lowW.
  - rewrite V. exact L.
Qed.
End lin3e511_win.

Module lin3e516_checkwin.
Import Individual62 lin3k_phi lin3s7_blk lin3e9_unit lin3e9_inv lin3e15_ucls lin3e15_cross lin3e35_kap lin3e35_hcr lin3e38_sz
 lin3e508_dist lin3e20_zone lin3e22_climb lin3e28_merge lin3e511_test lin3e511_win.
(* Only the unmarked input needs a clearance proof. The marked input,
   output and merge suffixes each dominate its scale and slack. *)
Definition ends cl d v t :=
 ub cl=3 /\ uD cl=Z.of_N d /\ d<=16 /\ d mod 4=0 /\ map unfz (uvi cl)=v /\
 NF v /\ NF t /\ (length v<5)%nat /\ length t=S (length v) /\
 Tv t+4*d=4*Tv v+20 /\
 slack_le (okGS v) (okGS (uvi cl)) /\ slack_le (okGS v) (okGS (uvo cl)) /\
 slack_le (okGS v) (okGS t).

Local Open Scope Z_scope.
(* If x is the landing word and d is its mark, the merge word is
   y = 4*(x-d)+20. Both tests use the same quotient z. *)
Lemma paired_digits cl d v t P h c x y :
 ends cl d v t -> RegSz P -> (exists a,Z.of_nat P=4*a) -> (5<=h /\ 2*h+h+2<=P)%nat ->
 (4*N.of_nat (2*P+1)+7<=4^N.of_nat h)%N ->
 (exists z, 3*Z.of_nat P+9+c+Z.of_N x=Z.of_N d+z*mZ h) ->
 (y+4*d=4*x+20 /\ 0<y<4^N.of_nat h)%N ->
 (x mod 4^N.of_nat (S (length v))=Tv v)%N -> okW (lowW x h) ->
 WokG (AP P) cl P h c=true /\
 mwin false P h h (Z.to_N ((12*Z.of_nat P+16+4*c) mod 4^Z.of_nat (S (S h))))=true.
Proof.
 intros (Ub & Ud & Bd & D4 & V & Fv & Ft & Lv & Lt & T & Si & So & St) R [a0 P4] [H L] B [z Q] [Y U] Rem W.
 assert (C3:c mod 4=3).
 { assert (X4:(x mod 4=0)%N) by (rewrite <-(lin3e19_cert.mod4_low x (length v)),Rem;apply Tv_mod4).
   rewrite mZ_4,(Z.mul_comm 4),Z.mul_assoc in Q. clear - Q P4 D4 X4. lia. }
 assert (G:(length v<h)%nat) by lia.
 assert (X:(x<4^N.of_nat h)%N) by (clear - Y U Bd B H L;lia).
 split.
 - refine (landing_suffix cl v P h c x Ub V Fv Si So ltac:(lia) B C3 _ X Rem W).
   destruct (lin3e35_wok.pow_divide 4 (Z.of_nat (S h)) (Z.of_nat (S P)) ltac:(lia)) as [a A].
   pose proof (pow4_L P) as D. rewrite A in D. fold (mZ h) in D.
   replace (AP P+uD cl-(c-3)) with (Z.of_N x+(2*a-z)*mZ h).
   + rewrite Z_mod_plus_full,Z.mod_small;[apply N2Z.id|].
     rewrite mZ_p4,quad_step,<-(radix_Z h). lia.
   + rewrite (AP_R P R),Ud,Z.mul_sub_distr_r,<-Z.mul_assoc. clear - D Q. lia.
 - set (M:=4^Z.of_nat (S (S h))).
   assert (E:M=4*mZ h) by (unfold M,mZ;rewrite (Nat2Z.inj_succ (S h)),Z.pow_succ_r by lia;reflexivity).
   assert (A:M=Z.of_N (4^N.of_nat (S (S h)))) by (rewrite N2Z.inj_pow,nat_N_Z;reflexivity).
   assert (D:Z.of_N y<M) by (rewrite A,!pow4_S;clear - U;lia).
   replace (12*Z.of_nat P+16+4*c) with (M-Z.of_N y+(z-1)*M).
   + rewrite Z_mod_plus_full,Z.mod_small by lia. rewrite A,<-N2Z.inj_sub by lia. rewrite N2Z.id.
     refine (merge_low P h h y ltac:(lia) L B (proj1 U) (proj2 U) _ _);[clear - Y;lia|].
     refine (swap_read _ _ x _ h Fv Ft Lt St _ _ Rem W);clear - G T Y;lia.
   + rewrite E,Z.mul_sub_distr_r,Z.mul_comm with (n:=4),Z.mul_assoc. clear - Y Q. lia.
Qed.
End lin3e516_checkwin.

Module lin3e38_win.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e19_can lin3e20_zone lin3e22_climb
 lin3e28_merge lin3e35_kap lin3e35_hcr lin3e35_wok lin3e37_winc lin3e38_sz lin3e38_k2 lin3e15_ucls lin3e15_cross lin3e15_inst.
Import lin3e508_dist lin3e510_size lin3e511_top lin3e511_test lin3e511_win lin3e516_checkwin
 lin3e83_law lin3e92_crossz lin3e93_sweep.
Local Open Scope Z_scope.
Section K.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P2 := Pnx (PK ka).
Let HR2 : RegSz P2. Proof. exact (regP2 ka Hk). Qed.
Lemma P2_u : 3 * Z.of_nat P2 = 184 * 4 ^ Z.of_nat ka - 40.
Proof. pose proof (P_u ka Hk) as E. unfold P2, Pnx. lia. Qed.
Lemma P2_ka : (4 * ka + 30 <= P2)%nat.
Proof. pose proof (P_ka ka Hk). unfold P2, Pnx. lia. Qed.
Lemma c2z3 : 3 * c2z ka = - 1192 * 4 ^ Z.of_nat ka - 23.
Proof. pose proof (lK_Z ka ltac:(lia)) as E. unfold c2z. lia. Qed.
Lemma c2K_m4 : c2K ka mod 4 = 3.
Proof.
  unfold c2K. rewrite mod_mZ_4. pose proof c2z3 as E.
  assert (E4 : exists w, c2z ka = 3 + w * 4).
  { exists ((c2z ka - 3) / 4).
    lia. }
  destruct E4 as [w Ew]. rewrite Ew. rewrite Z.mod_add by lia. reflexivity.
Qed.
(* The same marker serves the opening balance and the aged charges.
   Its low coefficient is 640+87*w, with 3200+30*w at position ka. *)
Theorem upper_window t r w y :
 (6<=t<=ka+3 /\ t<=r /\ 6<=r<=20*ka)%nat ->
 240*Z.of_nat r<=p4 t -> weighted t r w ->
 let h:=(ka+r-1)%nat in
 ((2*S h<=P0K ka)%nat -> exists z,15*y= -(5960*p4 ka+115)-(87+30*p4 ka)*w+p4 (S h)*z) ->
 WokG (AP P2) ucfz P2 h (y mod mZ h)=true /\
 mwin false P2 h h (Z.to_N ((12*Z.of_nat P2+16+4*(y mod mZ h)) mod 4^Z.of_nat (S (S h))))=true.
Proof.
 intros T R U h Y.
 destruct (marker_number t ka r w ltac:(lia) ltac:(lia) R U)
   as (x & A & X & F & O). fold h in X,O.
 assert (Space:(5<=h /\ 2*S h<=P0K ka /\ 2*h+h+2<=P2)%nat)
   by (pose proof (pK_big ka ltac:(lia));unfold P2,Pnx,PK,pK,h in *;lia).
 destruct Space as (H & W & P). pose proof P2_u as L0. rewrite <-p4_eq in L0.
 assert (G:(4*N.of_nat (2*P2+1)+7<=4^N.of_nat h)%N).
 { pose proof (quad_le (ka+5) h ltac:(unfold h;lia)) as Q.
   rewrite quad_plus in Q. change (p4 5) with 1024 in Q. rewrite <-(radix_Z h) in Q. clear - L0 Q. lia. }
 destruct (Y W) as [z V].
 assert (C:y mod mZ h=(-3*Z.of_nat P2-5-Z.of_N x) mod mZ h).
 { apply (lin3e493_match.cancel15 _ _ _ (-z)).
   rewrite (p4_eq (S h)) in V. unfold mZ. clear - A V L0.
   ring_simplify in A. ring_simplify in V. ring_simplify. lia. }
 rewrite C.
 assert (B:(4*x+4<4^N.of_nat h)%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_add,N2Z.inj_mul,radix_Z. exact X. }
 refine (paired_digits ucfz 4 [pB;pD;pD] [pB;pD;pD;pC] P2 h _ x (4*x+4) _ HR2 _ ltac:(lia) G _ _ F O).
 - vm_compute;repeat split;repeat constructor;congruence.
 - exists (Z.of_nat (PK ka)+2). unfold P2,Pnx. lia.
 - exists (-((-3*Z.of_nat P2-5-Z.of_N x)/mZ h)).
   rewrite Z.mod_eq by (pose proof (mZ_pos h);lia). ring.
 - clear - B;lia.
Qed.
(* The standard class is precisely the zero-weight window. *)
Lemma paired2 :
 WokG (AP P2) ucfz P2 (ka+5) (c2K ka)=true /\
 mwin false P2 (ka+5) (ka+5) (Z.to_N ((12*Z.of_nat P2+16+4*c2K ka) mod 4^Z.of_nat (S (S (ka+5)))))=true.
Proof.
 unfold c2K. replace (ka+5)%nat with (ka+6-1)%nat by lia.
 apply (upper_window 6 6 0 (c2z ka));[lia|change (p4 6) with 4096;lia| |].
 - unfold weighted. change (p4 6) with 4096. repeat split;try lia;apply Z.divide_0_r.
 - intros _. exists 0. pose proof c2z3. rewrite (p4_eq ka). lia.
Qed.
Theorem wok2_K : WokG (AP P2) ucfz P2 (ka + 5) (c2K ka) = true.
Proof. exact (proj1 paired2). Qed.
Theorem mwin2_K : mwin false P2 (ka + 5) (ka + 5) (Z.to_N ((12 * Z.of_nat P2 + 16 + 4 * c2K ka) mod 4 ^ Z.of_nat (S (S (ka + 5))))) = true.
Proof. exact (proj2 paired2). Qed.
End K.
End lin3e38_win.

Module lin3c7_cross.
Definition lowWL := lin3z09_word.lowDigits.
Lemma lowWL_eq T h : lowWL T h = lin3s7_blk.lowW T h.
Proof. apply lin3z09_word.lowDigits_eq. Qed.
End lin3c7_cross.

Module lin3e512_head.
Import Individual62 lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_inv lin3e19_head lin3e22_climb lin3e28_cert lin3e28_head.
(* The three-round response changes DAAA to DAAC. It leaves at
   least the slack of CDDD, the original ending of the companion. *)
Lemma carry_round a h : (4<=h)%nat -> a mod 1024=256 -> okW (lowW a h) ->
 rndK 3 (lowW (a-4) h)=Some (lowW (a-12) h,8%nat) /\ okW (lowW (a-12) h).
Proof.
 intros H R O. pose proof (N.div_mod a 1024 ltac:(lia)) as D. rewrite R in D.
 rewrite (read_suffix a (a/1024) 256 4 h H D eq_refl) in O.
 rewrite (read_suffix (a-4) (a/1024) 252 4 h H ltac:(change (4^N.of_nat 5) with 1024;lia) eq_refl).
 rewrite (read_suffix (a-12) (a/1024) 244 4 h H ltac:(change (4^N.of_nat 5) with 1024;lia) eq_refl).
 split.
 - apply rndK_app;[apply NF_lowW|reflexivity].
 - apply (okW_swap _ _ _ (NF_lowW _ _) O);[split;discriminate|reflexivity].
Qed.
Lemma head_common k d u y h c :
 (4<=h)%nat -> (y+1) mod 4=0 -> y+1<4^N.of_nat h ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 rndK k (lowW (a-4) h)=Some (lowW (a-d) h,u) ->
 (a-d) mod 4=0 -> a-d+N.of_nat u=a-4 ->
 okW (lowW (a-d) h) -> a+c+7<=M -> N.of_nat u<=c ->
 head1B k (lowW (y+1) h) c=true.
Proof.
 intros H R B M a Q A4 C O V J. destruct h as [|h];[lia|].
 assert (E:M=4*4^N.of_nat (S h)) by (unfold M;apply pow4_S).
 destruct (lin3e19_cert.read_rpf h (y+1) (a-4) R ltac:(fold M;unfold a;clear - B E;lia)) as [I W].
 rewrite I in W.
 rewrite lowW_S. cbn [head1B]. rewrite I,Q.
 pose proof (lin3e19_can.low_exact (a-d) (S h) A4 ltac:(fold M;clear - V;lia)) as P.
 set (b:=lowW (a-d) (S h)) in *.
 assert (Z:length b=S h) by apply lowW_length.
 assert (Y:forallb nfz b=true).
 { apply forallb_forall. pose proof (NF_lowW (a-d) (S h)) as N. unfold NF in N. rewrite Forall_forall in N. exact N. }
 destruct b as [|b r];[discriminate|]. rewrite (okW_okb _ O),Y,P,W,lowW_length.
 cbn [length] in Z. replace (length r) with h by lia. fold M.
 rewrite !andb_true_iff,!N.leb_le,N.eqb_eq. repeat split;try apply Nat.eqb_refl;lia.
Qed.
Lemma carry_head y h c :
 (4<=h)%nat -> (y+1) mod 4=0 -> y+1<4^N.of_nat h ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 a mod 1024=256 -> okW (lowW a h) -> a+c+7<=M -> 8<=c ->
 head1B 3 (lowW (y+1) h) c=true.
Proof.
 intros H R B M a A O V J.
 pose proof (N.div_mod a 1024 ltac:(lia)) as D.
 destruct (carry_round a h H A O) as [Q W].
 apply (head_common 3 12 8 y h c H R B Q);try assumption.
 - symmetry;apply (N.mod_unique _ _ (256*(a/1024)+61));clear - A D;lia.
 - change (a-12+8=a-4);clear - A D;lia.
Qed.
End lin3e512_head.

Module lin3e531_head.
Import Individual62 lin3k_phi lin3s7_blk lin3r20_jumpc lin3e19_head lin3e22_climb lin3e28_cert lin3e28_head.
(* The final B becomes a C, increasing the slack. This also
   changes the initial price read from y+5 to y+1 on row zero. *)
Lemma lighten a h : (1<=h)%nat -> a mod 16=8 -> okW (lowW a h) -> okW (lowW (a-4) h).
Proof.
 intros H A O. rewrite <- (Nat.add_0_r h).
 refine (scale_suffix 1 0 h a _ 8 4 H A _ eq_refl ltac:(split;discriminate) O).
 change (4^N.of_nat 0) with 1. clear - A;lia.
Qed.
Definition price_end x := x=20 \/ x=28 \/ x=44 \/ x=12.
Lemma fresh_head y h c :
 (4<=h)%nat -> (y+1) mod 4=0 -> y+1<4^N.of_nat h ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 a mod 16=8 -> okW (lowW a h) -> a+c+7<=M -> 8<=c ->
 head1B 0 (lowW (y+1) h) c=true.
Proof.
 intros H R B M a A O V J.
 apply (lin3e512_head.head_common 0 4 0 y h c H R B eq_refl);try assumption.
 - clear - A;lia.
 - change (a-4+0=a-4);lia.
 - exact (lighten a h ltac:(lia) A O).
 - change (0<=c);lia.
Qed.
End lin3e531_head.
