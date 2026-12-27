(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_r6_sym c0_to_c0_closure d31_to_e16_pi d40_to_r20_jumpc e115_to_e362_gate e232_to_e493_land e26_to_e485_digits
 e27_to_e28_merge e27_to_xv8_fall e28_to_e272_landing e35_to_e36_word e35_to_e702_cancel e38_to_e772_index e485_to_e486_res e487_to_e493_test
 e503_to_e538_tests e506_to_e508_land e83_to_e89_tokj e89_to_e701_range e92_to_e509_factor.
From L3 Require lin3e506_merge.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e509_amount.
Import lin3e9_unit lin3e9_inv lin3e35_kap lin3e508_dist lin3e83_law lin3e92_crossz lin3e92_inv lin3e493_match lin3e493_land lin3e506_land
 lin3e508_bound lin3e508_size lin3e92_wok lin3e485_value lin3e508_value lin3e508_land lin3e509_shift lin3e509_factor lin3e93_sweep.
Lemma reduced_word y x h k :
 residue15 y k (-32) -> (3<=k<=S h)%nat ->
 Z.of_N y mod mZ h=Z.of_N x ->
 (x mod 64=32)%N.
Proof.
 intros H K R. destruct (keep15 y 3 k (-32) ltac:(lia) H) as [z E].
 change (p4 3) with 64 in E. apply N2Z.inj. rewrite N2Z.inj_mod,<-R.
 change (Z.of_N 64) with 64. change (Z.of_N 32) with 32.
 assert (L:(64|mZ h)) by (unfold mZ;change 64 with (4^3);apply pow_div92;lia).
 destruct L as [a A]. rewrite A,Z.mul_comm,(Z.rem_mul_r _ 64 a) by (pose proof (mZ_pos h);lia).
 rewrite (Z.mul_comm 64 (_ mod a)),Z.mod_add,Z.mod_mod by lia.
 pose proof (Z.mod_pos_bound (Z.of_N y) 64 ltac:(lia)). rewrite Z.mod_eq in * by lia. lia.
Qed.
Lemma lower_word ka i j m h :
 (20<=ka)%nat -> (2<=j<=m)%nat -> (i=m+2*j)%nat ->
 (8<=m)%nat -> (2*m<=ka)%nat -> (S h=ka+(8*m+12))%nat ->
 let P:=PK ka in let r:=remT ka i j in
 exists x, (4*x+28<4^N.of_nat h)%N /\ (x mod 64=32)%N /\ lin3s7_blk.okW (lin3s7_blk.lowW x h) /\
 r mod mZ h=(AP P+1-Z.of_N x) mod mZ h.
Proof.
 intros K J I M T W P r.
 pose proof (uniform_lower ka i j K (proj1 J) ltac:(lia) ltac:(lia)) as L.
 fold P r in L. apply (proj2 (lower_iff P _ ltac:(unfold P,PK;lia))) in L.
 destruct L as (_ & _ & Y & _ & _ & u & d & D & _ & O & _). rewrite <-D in O.
 destruct (early_data ka i j ltac:(lia) (proj1 J) ltac:(lia)) as (_ & [B _] & _). fold r in B.
 pose proof (low_ident ka i j m K (proj1 J) I M) as F. fold r in F.
 set (y:=Z.to_N (Y1 P (Z.to_N r))) in *.
 assert (V:Z.of_N y=AP P+1-r).
 { unfold y. rewrite Z2N.id by exact Y. unfold Y1. rewrite N2Z.inj_div,Z2N.id by lia.
   change (Z.of_N 4) with 4. rewrite Z.mod_eq in F by lia. lia. }
 destruct (residue_total ka i j m y K (proj1 J) I M T V) as [X [z A]].
 destruct (whole_amount ka m j ltac:(lia) J) as (x & E & U).
 rewrite <-W,quad_step in U. rewrite <-E,<-W,p4_eq in A. fold (mZ h) in A.
 assert (R:Z.of_N y mod mZ h=Z.of_N x).
 { rewrite (cancel15 h (Z.of_N x) (Z.of_N y) (-z)) by (ring_simplify;lia).
   apply Z.mod_small. unfold mZ. rewrite <-p4_eq,quad_step. lia. }
 exists x. split.
 { apply N2Z.inj_lt. rewrite N2Z.inj_add,N2Z.inj_mul,lin3e485_value.radix,<-p4_eq. change (4*Z.of_N x+28<p4 h).
   pose proof (factor_fits ka m j J) as (_ & _ & _ & B1). rewrite <-W,quad_step in B1.
   pose proof (quad_le 6 h ltac:(clear - K W;lia)) as B2. change (p4 6) with 4096 in B2. clear - E B1 B2. lia. }
 split;[exact (reduced_word y x h (2*m) X ltac:(clear - T M W;lia) R)|].
 split.
 - assert (H:(h<=P)%nat) by (clear - K W T;pose proof (pK_big ka ltac:(lia));unfold P,pK,PK in *;lia).
   pose proof (retain_ok _ _ h H O) as G. rewrite lin3r20_jumpc.lowW_mod in G.
   replace (y mod 4^N.of_nat (S h))%N with x in G;[exact G|].
   apply N2Z.inj. rewrite N2Z.inj_mod,radix. symmetry. exact R.
 - rewrite <-R. replace r with (AP P+1-Z.of_N y) at 1 by (clear - A P R V r y;lia).
   rewrite Zminus_mod_idemp_r. reflexivity.
Qed.
End lin3e509_amount.

Module lin3e509_test.
Import Individual62 lin3s7_blk lin3r20_jumpc lin3e35_kap lin3e28_crit lin3e28_merge lin3e487_test lin3e509_shift.
Local Open Scope N_scope.
Theorem shared ka h x :
 (10<=ka)%nat -> (ka+7<=h)%nat -> (2*(ka+4)+h+2<=PK ka)%nat ->
 4*x+28<4^N.of_nat h -> x mod 64=32 -> okW (lowW x h) ->
 mwin true (PK ka) (ka+4) h (4^N.of_nat (S (S h))-(4*x+28))=true.
Proof.
 intros K J P B R O.
 pose proof (shifted_ok x h ltac:(lia) R O) as [G H].
 destruct (merge_space ka K) as [A F].
 assert (More:4^N.of_nat (S (ka+7))<=4^N.of_nat (S h))
    by (apply N.pow_le_mono_r;lia).
 set (M:=4^N.of_nat (S (S h))).
 assert (E:M=4*4^N.of_nat (S h)) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 assert (W:4^N.of_nat (S h)=4*4^N.of_nat h) by (rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 set (v:=4*x+28) in *. set (y:=4*x+32) in *.
 assert (Z:y=v+4) by (unfold y,v;lia).
 assert (D:0<v) by (unfold v;lia).
 assert (V:y mod 64=32).
 { pose proof (N.div_mod x 64 ltac:(lia)). unfold y. symmetry. apply (N.mod_unique _ _ (4*(x/64)+2));(first [clear - H0 K R; lia | clear; lia | lia]). }
 assert (U:crB4 (S (PK ka)) (S h) y=true).
 { unfold crB4. rewrite G. cbn [andb]. apply N.leb_le.
   pose proof (Tv_lowW y (S h)) as L. fold M in L |- *. rewrite (N.mod_small y M) in L by (clear - B E K L M R W Z v y; lia). (clear - B E F K L M More R W Z v y; lia). }
 assert (L:(M-v) mod 4=0).
 { replace (M-v) with ((4^N.of_nat (S h)-x-7)*4) by (unfold v in *;(clear - B E K M R V W Z y; lia)).
   apply N.Div0.mod_mul. }
 unfold mwin. cbv zeta. fold M.
 replace ((M+4-(M-v)) mod M) with y by (replace (M+4-(M-v)) with y by (clear - B E K L M R V W Z v y; lia);symmetry;apply N.mod_small;(clear - B D E K L M R V W Z v y; lia)).
 replace ((M-(M-v)) mod M) with v by (replace (M-(M-v)) with v by (clear - B E K M R V W Z v y; lia);symmetry;apply N.mod_small;(clear - B E K M R W Z v y; lia)).
 rewrite U,H,L,V,N.div_small by (clear - B v; lia).
 rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le,!negb_true_iff,!N.eqb_neq.
 repeat split;try reflexivity;(first [clear - A B E F J K M More P R V W Z v y; lia | clear - K; lia | clear - J; lia | clear - P; lia | clear - A; lia | clear - B E F J K M More P R V W Z v y; lia | clear - B E K M R V W Z v y; lia | lia]).
Qed.
End lin3e509_test.

Module lin3e509_window.
Import lin3e9_unit lin3e9_inv lin3e35_kap lin3e35_hcr lin3e83_law lin3e92_crossz lin3e92_inv lin3e493_land lin3e35_cst lin3e485_value lin3e35_wok
 lin3e92_wok lin3e28_merge lin3e35_mwin lin3e509_test lin3e509_amount.
Lemma window_res ka h x r :
 (20<=ka)%nat -> (S h<=PK ka)%nat ->
 (4*x+28<4^N.of_nat h)%N ->
 let P:=PK ka in
 r mod mZ h=(AP P+1-Z.of_N x) mod mZ h ->
 Z.to_N ((12*Z.of_nat P+16+4*(r mod mZ h)) mod 4^Z.of_nat (S (S h)))=
 (4^N.of_nat (S (S h))-(4*x+28))%N.
Proof.
 intros K H U P R. fold P in H.
 set (M:=4^Z.of_nat (S (S h))).
 assert (E:M=4*mZ h) by (unfold M,mZ;rewrite (Nat2Z.inj_succ (S h)),Z.pow_succ_r by lia;reflexivity).
 pose proof (mZ_pos h).
 assert (V:0<Z.of_N (4*x+28)<M).
 { apply N2Z.inj_lt in U. rewrite lin3e485_value.radix in U.
   assert (D:4^Z.of_nat h<=M) by (unfold M;apply Z.pow_le_mono_r;(clear - H0 P;lia)). lia. }
 apply N2Z.inj. rewrite Z2N.id by (apply Z.mod_pos_bound;lia).
 rewrite N2Z.inj_sub by (apply N2Z.inj_le;rewrite lin3e485_value.radix;lia).
 rewrite lin3e485_value.radix. fold M.
 rewrite R,E,<- (Z.mul_mod_distr_l _ _ 4) by lia. rewrite Zplus_mod_idemp_r. rewrite <-E.
 pose proof (AP_K ka ltac:(lia)) as A. fold P in A. pose proof (pow4_L P) as Y.
 assert (G:(M | 4^Z.of_nat (S P))) by (unfold M;apply pow_div92;(clear - H H0 P;lia)).
 destruct G as [a G].
 replace (12*Z.of_nat P+16+4*(AP P+1-Z.of_N x)) with
   (M-Z.of_N (4*x+28)+(8*a-1)*M) by (rewrite N2Z.inj_add,N2Z.inj_mul;ring_simplify;(clear - A E G H0 M P Y;lia)).
 clear - V. rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.
Theorem lower_window ka i j :
 (20<=ka)%nat -> (2<=j)%nat -> (2*j+8<=i<=12*ka)%nat -> (3*j<=i)%nat ->
 let P:=PK ka in let r:=remT ka i j in
 exists h, mwin true P (ka+4) h (Z.to_N ((12*Z.of_nat P+16+4*(r mod mZ h)) mod 4^Z.of_nat (S (S h))))=true.
Proof.
 intros K J I L P r. destruct (le_dec (2*i) (ka+4*j)) as [D|D].
 2:{ exists (hK ka). unfold r. rewrite (remT_resH ka ltac:(lia) i j J (enough_exponent ka i j J ltac:(lia))).
     exact (mwin_K ka ltac:(lia)). }
 set (m:=(i-2*j)%nat).
 set (h:=(ka+(8*m+11))%nat).
 assert (W:(S h=ka+(8*m+12))%nat) by (unfold h;lia).
 assert (T:(2*m<=ka)%nat) by (unfold m;lia).
 assert (U:(2*(ka+4)+h+2<=P)%nat) by (pose proof (pK_big ka ltac:(clear - K;lia));unfold P,PK,pK in *;(clear - H I K T W h m;lia)).
 destruct (lower_word ka i j m h K ltac:(unfold m;lia) ltac:(unfold m;lia) ltac:(unfold m;lia) T W)
   as (x & B & Q & O & R). fold P r in R.
 exists h. unfold P. rewrite (window_res ka h x r K ltac:(fold P;(clear - I K P Q U h r;lia)) B R).
 exact (shared ka h x ltac:(clear - K;lia) ltac:(clear - I P Q W h m r;lia) U B Q O).
Qed.
End lin3e509_window.

Module lin3e509_merge.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e35_kap lin3e115_entry lin3e92_inv lin3e27_merge lin3e35_size lin3e9_unit lin3e9_inv lin3e493_land
 lin3e28_free lin3e503_direct lin3e506_merge lin3e506_land lin3e508_land lin3e509_window.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem uniform_merge ka i j :
 (20<=ka)%nat -> (2<=j)%nat -> (2*j+8<=i<=12*ka)%nat -> (3*j<=i)%nat ->
 lowerMerge ka i j.
Proof.
 intros B J I L. assert (K:(3<=ka)%nat) by lia.
 set (P:=PK ka). set (t:=remT ka i j).
 destruct (early_data ka i j ltac:(lia) J ltac:(lia)) as (_ & [G _] & _ & A).
 fold P t in G. assert (T:0<=t) by lia.
 assert (HP:(1<=P)%nat) by (unfold P,PK;lia).
 pose proof (proj2 (lower_iff P _ HP) (uniform_lower ka i j B J I L)) as Land.
 destruct (e9_child P HP _ Land) as (Hs & _ & U0 & Hb & _).
 fold t in Hs,U0,Hb. rewrite Z2N.id in U0,Hb by exact T.
 rewrite <-(KR_KU _ HP) in U0.
 set (s:=exS P (Z.to_N t)) in *. set (n:=exN P (Z.to_N t)) in *.
 assert (U:3*Z.of_N s+Z.of_N n=KR P-3*t) by (clear - U0;lia).
 destruct (lower_window ka i j B J I L) as [h Win]. fold P t in Win.
 unfold bandR in A. apply Z.leb_le in A. fold P t in A.
 pose proof (hhbc_K ka K) as Hh. pose proof (D0_K ka K) as ED.
 fold P in Hh,ED.
 assert (S1 : psi (FO (S P) tE) (LpN (S P) + 1) - psi (FO (S P) tE) 0 +
    Z.of_nat (lin3s3_fdesc.usedEndF (S P) t1) + Z.of_nat (cQ (S P)) < KR P - 4*t).
 { clear - Hh A. lia. }
 assert (S3:0<=2*4^Z.of_nat (S P)-(KR P+Cw (S P) true)+Z.of_N (6*LpN P-6)+4*t<=4^Z.of_nat P)
   by (rewrite ED;clear - T A;lia).
 assert (L6:(6<=6*LpN P-4)%N) by (pose proof (hl_K ka K);unfold P;(clear - H HP P t; lia)).
 assert (E:Z.of_N (bOf (S P) s)+(6*Z.of_N (LpN P)-4-Z.of_N (6*LpN P-4))=KR P-4*t)
    by (clear - L6 Hb;lia).
 destruct (mergeB_trail true P (ka+4) h s n (KR P) t (t mod mZ h)
   Hs Hb U S1 (band6 _ _ S3) eq_refl ltac:(rewrite ED;exact Win))
   as (q & rho & m & EM & _).
 rewrite <-Hb in S1.
 apply (proj1 (paid_test P s n (6*LpN P-4) (KR P) t (12*Z.of_nat P+16)
    ltac:(unfold P,PK,P0K;(clear - G HP L6 P T t; lia)) Hs L6 ltac:(symmetry;exact ED) E S1)).
 exists q,rho,m. exact EM.
Qed.
End lin3e509_merge.
