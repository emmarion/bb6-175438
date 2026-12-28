(* 10 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From L3 Require Import d0_to_e18_cycle e112_to_e216_room e210_to_e690_price e21_to_e196_balance e22_aend_to_aend e35_to_e702_origin e37_to_e127_toti
 e38_to_e239_charge e38_to_e38_fin e39_to_e311_floor e39_to_w48_pow e482_to_e575_prices e508_to_e510_size e516_to_e581_gate e89_to_e493_accept e9_to_e16_pi.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e481_width.
Import lin3e35_kap lin3e35_hcr lin3e36_res lin3e216_room lin3e213_train lin3e93_sweep.
Local Open Scope nat_scope.
Definition child_size ka := 2*S (PK ka)+2.
Lemma radix_Z k : Z.of_N (4^N.of_nat k)=p4 k.
Proof.
 rewrite N2Z.inj_pow,p4_eq.
 replace (Z.of_N (N.of_nat k)) with (Z.of_nat k) by lia. reflexivity.
Qed.
Lemma size_eq ka : 3<=ka ->
 (3*(8*Z.of_nat (child_size ka)+7)=736*p4 ka-139)%Z.
Proof.
 intro K. pose proof (PZ ka K). pose proof (lK_Z ka ltac:(lia)).
 unfold child_size,PK. rewrite p4_eq. lia.
Qed.
Theorem min_width ka k : 3<=ka ->
 ((8*N.of_nat (child_size ka)+7<=4^N.of_nat k)%N <-> ka+4<=k).
Proof.
 intro K. pose proof (size_eq _ K) as S.
 pose proof (radix_Z k).
 split.
 - intros H0. destruct (le_dec (ka+4) k);[assumption|].
   pose proof (compare_p4 k (ka+3) ltac:(lia)) as U.
   replace (ka+3) with (Datatypes.S (Datatypes.S (Datatypes.S ka))) in U by lia.
   rewrite !lin3e213_train.fourS in U. lia.
 - intro L. pose proof (compare_p4 (ka+4) k L) as U.
   replace (ka+4) with (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S ka)))) in U by lia.
   rewrite !lin3e213_train.fourS in U. lia.
Qed.
End lin3e481_width.

Module lin3e510_credit.
Import lin3e508_dist lin3e508_bound lin3e93_sweep.
Lemma sign_dist y e x : residue15 y e x ->
 ~ (15|x) -> -p4 e<=x -> 2*x<=p4 e -> p4 e<=30*distance y e.
Proof.
 intros H B A C. destruct (dist_mod _ _ _ H) as [D [v V]].
 assert (P:0<15*distance y e+x).
 { destruct (Z_lt_ge_dec 0 (15*distance y e+x));[assumption|].
   exfalso. apply B.
   pose proof (quad_pos e). assert (R:0<=v) by nia. assert (0<=p4 e*v) by nia.
   exists (-distance y e). lia. }
 pose proof (quad_pos e). assert (1<=v) by nia. nia.
Qed.
End lin3e510_credit.

Module lin3e510_spans.
Import lin3e508_dist lin3s7_blk lin3r20_jumpc lin3e508_bound lin3e481_width lin3e93_sweep lin3e510_credit.
Lemma large_step y i e c : (6<=e<=S i)%nat ->
 120*Z.of_nat (S i)<=p4 e ->
 residue15 y e c -> ~ (15|c) -> -p4 e<=c -> 2*c<=p4 e ->
 room y i.
Proof.
 intros [L U] P H B A C. pose proof (sign_dist y e c H B A C).
 unfold room. pose proof (dist_le y e (S i) U). lia.
Qed.
Lemma scale_bound e : (6<=e)%nat -> 240*Z.of_nat e<=p4 e.
Proof. intro H. induction H;[change (p4 6) with 4096;lia|rewrite quad_step;lia]. Qed.
(* A number y is read in base 4. 15*y is c modulo 4^t and a modulo 4^ka, with c and a small. If the lowest digits of y pass the test okW, all digits below ka+r pass it. *)
Theorem seeded_credit y s b t ka r c a :
 (6<=s<=S b)%nat -> (s<=t<=ka)%nat -> (t<=r)%nat -> 240*Z.of_nat r<=p4 t ->
 okW (lowW y b) -> residue15 y t c ->
 ~ (15|c) -> -p4 s<=c -> 2*c<=p4 s ->
 ~ (15|a) -> -p4 r<=a -> 2*a<=p4 r -> residue15 y ka a ->
 okW (lowW y (ka+r-1)).
Proof.
 intros H K T B O X D V W A L U Y. apply (room_ok y b _ O). intros i [J0 I].
 destruct (le_dec (S i) (2*r)) as [J|J].
 - set (e:=Nat.min (S i) t).
   pose proof (quad_le s e ltac:(lia)) as R.
   apply (large_step y i e c);try assumption;try lia.
   + destruct (le_dec (S i) t).
     * unfold e. rewrite Nat.min_l by lia. pose proof (scale_bound (S i) ltac:(lia));lia.
     * unfold e. rewrite Nat.min_r by lia. lia.
   + exact (keep15 _ e t _ ltac:(lia) X).
 - set (e:=Nat.min (S i) ka).
   pose proof (quad_le r e ltac:(lia)).
   pose proof (scale_bound e ltac:(lia)).
   apply (large_step y i e a);try assumption;try lia.
   exact (keep15 _ e ka _ ltac:(lia) Y).
Qed.
(* The lowest k digits of y are determined by c: 1-16^k is a multiple of 15, so its quotient is the inverse of 15 modulo 4^k. *)
Definition lowest k c := Z.to_N ((c*((1-p4 (k+k))/15)) mod p4 k).
Lemma lowest_eq y t c k : residue15 y t c -> (k<=t)%nat -> (y mod 4^N.of_nat k)%N=lowest k c.
Proof.
 intros X L. destruct (keep15 y k t c L X) as [z E].
 assert (V:exists v,1-p4 (k+k)=v*15).
 { clear. induction k as [|k [v IH]];[exists 0;reflexivity|]. exists (16*v-1).
   replace (S k+S k)%nat with (S (S (k+k))) by lia. rewrite !quad_step. lia. }
 destruct V as [v V]. unfold lowest. rewrite V,Z.div_mul by lia.
 pose proof (quad_pos k) as P. apply N2Z.inj. rewrite N2Z.inj_mod,radix_Z,Z2N.id by (apply Z.mod_pos_bound;exact P).
 rewrite quad_plus in V. replace (Z.of_N y) with (c*v+(p4 k*Z.of_N y+z*v)*p4 k) by nia.
 apply Z.mod_add. lia.
Qed.
Definition seedFits s c := (negb (c mod 15 =? 0) && (-p4 s<=?c) && (2*c<=?p4 s) && okb (lowW (lowest s c) (s-1)))%bool.
Theorem one_credit y s t ka r c a :
 seedFits s c=true -> (6<=s<=t)%nat -> (t<=ka)%nat -> (t<=r)%nat -> 240*Z.of_nat r<=p4 t ->
 residue15 y t c -> ~ (15|a) -> -p4 r<=a -> 2*a<=p4 r -> residue15 y ka a ->
 okW (lowW y (ka+r-1)).
Proof.
 unfold seedFits. rewrite !andb_true_iff,negb_true_iff,Z.eqb_neq,!Z.leb_le. intros (((N & L0) & U0) & O) S0 K T B X A L U Y.
 apply (seeded_credit y s (s-1) t ka r c a);try assumption;try lia.
 - rewrite lowW_mod. replace (S (s-1)) with s by lia. rewrite (lowest_eq y t c s X) by lia. exact (okb_ok _ O).
 - intro D. apply N. exact (proj2 (Z.mod_divide c 15 ltac:(lia)) D).
Qed.
(* The two words of a contact: 15*y = A + 4^ka * B, and a = 4^(ka+r) - (2*y+2). A is c modulo 4^t. The numbers y+e, a and a-f all pass the test, and the lowest digits of y+n and a are known. *)
Theorem two_words s t ka r c e f A B y :
 seedFits s (c+15*Z.of_N e)=true -> seedFits s (-2*c-30)=true -> seedFits s (-2*c-30-15*Z.of_N f)=true ->
 (e<=12 /\ f<=12)%N -> (6<=s<=t)%nat -> (t<=ka)%nat -> (t<=r)%nat -> 240*Z.of_nat r<=p4 t ->
 (exists b, A=c+p4 t*b) -> ~ (15|A) -> 0<=A -> 4*A<=p4 r ->
 15*Z.of_N y=A+p4 ka*B ->
 let h:=(ka+r-1)%nat in let M:=(4^N.of_nat (S h))%N in let a:=(M-(2*y+2))%N in
 (8*y<M)%N ->
 (forall k n, (k<=t)%nat -> ((y+n) mod 4^N.of_nat k)%N=lowest k (c+15*Z.of_N n) /\ (a mod 4^N.of_nat k)%N=lowest k (-2*c-30)) /\
 okW (lowW (y+e) h) /\ okW (lowW a h) /\ okW (lowW (a-f) h).
Proof.
 intros F1 F2 F3 J S0 K T V [b D] N L U E h M a W.
 assert (R:4096<=p4 r) by exact (quad_le 6 r ltac:(lia)). pose proof (quad_pos ka) as P.
 assert (M0:Z.of_N M=p4 ka*p4 r).
 { unfold M. rewrite radix_Z,<-quad_plus. f_equal. unfold h;lia. }
 assert (AU:Z.of_N a=Z.of_N M-(2*Z.of_N y+2)).
 { unfold a. rewrite N2Z.inj_sub by lia. rewrite N2Z.inj_add,N2Z.inj_mul. reflexivity. }
 assert (G:(f<=a)%N) by lia.
 assert (H:residue15 y ka A) by (exists B;exact E).
 assert (X:residue15 a ka (-2*A-30)).
 { exists (15*p4 r-2*B). rewrite AU,M0. ring_simplify. clear - E;lia. }
 assert (H0:residue15 y t c) by (apply (shrink15 y t ka c b K);rewrite <-D;exact H).
 assert (X0:residue15 a t (-2*c-30)).
 { apply (shrink15 a t ka (-2*c-30) (-2*b) K). replace (-2*c-30+p4 t*(-2*b)) with (-2*A-30) by (rewrite D;ring). exact X. }
 assert (Add:forall k x,residue15 y k x -> residue15 (y+e) k (x+15*Z.of_N e)).
 { intros k x [z Z0]. exists z. rewrite N2Z.inj_add. lia. }
 assert (Sub:forall k x,residue15 a k x -> residue15 (a-f) k (x-15*Z.of_N f)).
 { intros k x [z Z0]. exists z. rewrite N2Z.inj_sub by exact G. lia. }
 split;[intros k n Q;split;[|exact (lowest_eq a t _ k X0 Q)];apply (lowest_eq _ t _ k);[|exact Q]|split;[|split]].
 - destruct H0 as [z Z0]. exists z. rewrite N2Z.inj_add. lia.
 - apply (one_credit _ s t ka r _ (A+15*Z.of_N e) F1 S0 K T V (Add _ _ H0));[|lia|lia|exact (Add _ _ H)].
   intros [v Q]. apply N. exists (v-Z.of_N e). lia.
 - apply (one_credit _ s t ka r _ (-2*A-30) F2 S0 K T V X0);[|lia|lia|exact X].
   intros [v Q]. apply N. exists (8*(-v-2)-A). lia.
 - apply (one_credit _ s t ka r _ (-2*A-30-15*Z.of_N f) F3 S0 K T V (Sub _ _ X0));[|lia|lia|exact (Sub _ _ X)].
   intros [v Q]. apply N. exists (8*(-v-2-Z.of_N f)-A). lia.
Qed.
End lin3e510_spans.

Module lin3e511_top.
(* The number x with 15*x = c+87*S+4^ka*(g+30*S), for a small multiple S of 15 and 4^t: its lowest digits are those of c/15, and all pass the test. *)
Import lin3e508_dist lin3s7_blk lin3e508_bound lin3e510_spans lin3e93_sweep lin3e35_hcr lin3e35_kap.
Definition numberFits s n c g := (seedFits s c && ((c+g) mod 15=?0) && (g mod 5=?0) && (0<=?c) && (0<=?g) && (64*c<=?p4 n) && (64*g<=?p4 n))%bool.
Theorem marker_number s n c g t ka r S :
 numberFits s n c g=true -> (6<=s<=t /\ t<=ka /\ t<=r /\ n<=r)%nat -> 240*Z.of_nat r<=p4 t ->
 (15|S) -> (p4 t|S) -> 1<=S /\ 6000*S<=p4 r ->
 exists x:N, 15*Z.of_N x=c+87*S+p4 ka*(g+30*S) /\ 4*Z.of_N x+20<p4 (ka+r-1) /\
  (forall k, (k<=t)%nat -> (x mod 4^N.of_nat k)%N=lowest k c) /\ okW (lowW x (ka+r-1)).
Proof.
 unfold numberFits. rewrite !andb_true_iff,!Z.eqb_eq,!Z.leb_le. intros ((((((F & Hm) & Hn) & C) & G) & Uc) & Ug) (K & T & R & J) B [a E] [b D] [S0 U].
 apply Z.div_exact in Hm;[|lia]. apply Z.div_exact in Hn;[|lia]. set (m:=(c+g)/15) in *. set (n0:=g/5) in *. pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L.
 pose proof (quad_pos ka) as Q. pose proof (quad_le _ _ J) as V. pose proof (quad_le 6 r ltac:(lia)) as I. change (p4 6) with 4096 in I.
 set (x:=m+n0*Z.of_N (lK ka)+a*(87+30*p4 ka)).
 assert (A:15*x=c+87*S+p4 ka*(g+30*S)) by (unfold x;rewrite E;ring_simplify;clear - Hm Hn L;nia).
 assert (X:Z.of_N (Z.to_N x)=x) by (rewrite Z2N.id by (clear - A Q C G S0;nia);reflexivity).
 assert (Y:residue15 (Z.to_N x) t c).
 { exists (87*b+p4 (ka-t)*(g+30*S)). rewrite X,A. replace (p4 ka) with (p4 t*p4 (ka-t)) by (rewrite <-quad_plus;f_equal;lia). rewrite D at 1. ring. }
 exists (Z.to_N x). rewrite X. split;[exact A|]. split;[|split].
 - assert (M:p4 ka*p4 r=4*p4 (ka+r-1)) by (rewrite <-quad_plus,<-quad_step;f_equal;lia).
   pose proof (quad_le 6 ka ltac:(lia)) as H. change (p4 6) with 4096 in H.
   assert (32*(c+87*S)<=p4 r /\ 32*(g+30*S)<=p4 r) by (clear - S0 U V Uc Ug;lia). clear - A H0 M I H. nia.
 - intros k H. exact (lowest_eq _ t c k Y H).
 - apply (one_credit _ s t ka r c (c+87*S) F K T R B Y);[|clear - C S0 I;lia|clear - C S0 U V Uc;lia|exists (g+30*S);rewrite X;exact A].
   unfold seedFits in F. rewrite !andb_true_iff,negb_true_iff,Z.eqb_neq in F. destruct F as [[[N _] _] _].
   intros [v W]. apply N. replace c with ((v-87*a)*15) by (clear - W E;lia). apply Z.mod_mul. lia.
Qed.
End lin3e511_top.

Module lin3e516_checkwin.
Import Individual62 lin3k_phi lin3s7_blk lin3e9_unit lin3e9_inv lin3e15_ucls lin3e35_kap lin3e35_hcr lin3e38_sz lin3e38_lvl lin3e92_wok lin3e481_width
 lin3e508_dist lin3e20_zone lin3e22_climb lin3e40_lvg lin3e40_reg lin3e511_test lin3e516_unit lin3e93_sweep.
Lemma mark_value P u h x : RegSz P -> (h<=P)%nat -> 0<=u -> 4*Z.of_N x<p4 h ->
 Z.to_N ((AP P+u-((-3*Z.of_nat P-9+u-Z.of_N x) mod mZ h-3)) mod mZ h)=x.
Proof.
 intros R H U X. pose proof (lin3e38_sz.AP_R P R) as A. pose proof (pow4_L P) as D.
 assert (G:(mZ h|4^Z.of_nat (S P))) by (unfold mZ;apply pow_div92;lia). destruct G as [z G].
 replace (AP P+u-((-3*Z.of_nat P-9+u-Z.of_N x) mod mZ h-3)) with (AP P+u+3-(-3*Z.of_nat P-9+u-Z.of_N x) mod mZ h) by ring.
 rewrite Zminus_mod_idemp_r.
 replace (AP P+u+3-(-3*Z.of_nat P-9+u-Z.of_N x)) with (Z.of_N x+2*z*mZ h) by (ring_simplify;lia).
 rewrite Z.mod_add by (pose proof (mZ_pos h);lia).
 rewrite Z.mod_small;[apply N2Z.id|unfold mZ;rewrite <-p4_eq,quad_step;lia].
Qed.
Lemma mark_debit P e h x : (0<e)%N -> 4*Z.of_N x+4*Z.of_N e<p4 h ->
 Z.to_N ((12*Z.of_nat P+16+4*((-3*Z.of_nat P-4-Z.of_N e-Z.of_N x) mod mZ h)) mod 4^Z.of_nat (S (S h)))=(4^N.of_nat (S (S h))-(4*x+4*e))%N.
Proof.
 intros Y X. set (M:=4^Z.of_nat (S (S h))).
 assert (E:M=4*mZ h) by (unfold M,mZ;rewrite (Nat2Z.inj_succ (S h)),Z.pow_succ_r by lia;reflexivity).
 assert (U:M=16*p4 h) by (unfold M;rewrite <-p4_eq,!quad_step;ring).
 pose proof (mZ_pos h). apply N2Z.inj. rewrite Z2N.id by (apply Z.mod_pos_bound;lia).
 rewrite N2Z.inj_sub by (apply N2Z.inj_le;rewrite radix_Z,p4_eq;fold M;lia). rewrite radix_Z,p4_eq. fold M.
 rewrite E,<-(Z.mul_mod_distr_l _ _ 4) by lia. rewrite Zplus_mod_idemp_r,<-E.
 replace (12*Z.of_nat P+16+4*(-3*Z.of_nat P-4-Z.of_N e-Z.of_N x)) with (M-Z.of_N (4*x+4*e)+(-1)*M) by lia.
 rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.
Lemma floor_size ka i : (3<=ka)%nat -> 3*Z.of_nat (PL ka i)+8<=46*p4 (ka+i).
Proof.
 intro K. pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L. induction i as [|i IH].
 - rewrite Nat.add_0_r. cbn [PL]. unfold PK,P0K. lia.
 - rewrite Nat.add_succ_r,quad_step. cbn [PL]. unfold Pnx. lia.
Qed.
Lemma floor_first ka i : (2*P0K ka+2<=PL ka i)%nat.
Proof. induction i as [|i IH];cbn [PL];unfold PK,Pnx in *;lia. Qed.
(* The level of a class, tested at the marker x behind the size PL ka (S i). *)
Theorem mark_ready cl t ka i h x lam kap : marks cl t -> ClsOb cl -> 2<=lam ->
 (3<=ka)%nat -> (2*S h<=P0K ka /\ ka+i+5<=h)%nat ->
 4*Z.of_N x+20<p4 h -> (x mod 4^N.of_nat (S (length (uvi cl)))=Tv (uvi cl))%N -> okW (lowW x h) ->
 let P:=PL ka (S i) in
 LvG cl P h ((-3*Z.of_nat P-9-Z.of_N x) mod mZ h) lam kap (Z.of_N (RloG cl P)) ((4^Z.of_nat P-(12*Z.of_nat P+16))/4) false h (12*Z.of_nat P+16).
Proof.
 intros C O L K (W & H) X F D P. pose proof (floor_first ka (S i)) as V. fold P in V.
 assert (G:(4*N.of_nat (2*P+1)+7<=4^N.of_nat h)%N).
 { pose proof (floor_size ka (S i) K) as B. fold P in B. pose proof (quad_le _ _ H) as Q. rewrite quad_plus in Q. change (p4 5) with 1024 in Q.
   rewrite Nat.add_succ_r,quad_step in B. rewrite <-(radix_Z h) in Q. pose proof (quad_pos (ka+i)). clear - B Q;lia. }
 assert (B:(4*x+20<4^N.of_nat h)%N) by (apply N2Z.inj_lt;rewrite N2Z.inj_add,N2Z.inj_mul,radix_Z;exact X).
 pose proof C as (N0 & Ub & Ud & _ & _ & _ & _ & _ & S0).
 apply (lvg_PL cl ka (S i) h _ lam kap false h K L O);[rewrite Ud;lia|..];fold P.
 - apply (mark_landing cl t P h _ x C ltac:(lia) G);try assumption;[..|clear - B;lia].
   + rewrite mod_mZ_4. pose proof (Tv_mod4 (uvi cl)) as T. rewrite <-F,Nat2N.inj_succ,N.pow_succ_r',N.Div0.mod_mul_r,N.mul_comm,N.Div0.mod_add,N.Div0.mod_mod in T.
     pose proof (N.div_mod x 4 ltac:(lia)) as Z0. rewrite T in Z0. unfold P. cbn [PL]. unfold Pnx. clear - Z0. rewrite Z.mod_eq by lia. generalize (PL ka i). intro n. lia.
   + replace (-3*Z.of_nat P-9-Z.of_N x) with (-3*Z.of_nat P-9+0-Z.of_N x) by ring.
     exact (mark_value P 0 h x (regPL ka _ K) ltac:(clear - W V;lia) ltac:(clear;lia) ltac:(clear - X;lia)).
 - replace (-3*Z.of_nat P-9-Z.of_N x) with (-3*Z.of_nat P-4-Z.of_N 5-Z.of_N x) by ring.
   rewrite (mark_debit P 5 h x) by (clear - X;lia).
   exact (follow_merge _ t 5 P h h x S0 ltac:(clear;lia) ltac:(clear - K H N0;lia) ltac:(clear - W V;lia) G B F D).
Qed.
End lin3e516_checkwin.

Module lin3e514_wide.
Import lin3e508_dist lin3s7_blk lin3e510_size lin3e510_spans lin3e93_sweep.
Lemma min_room t : (8<=t)%nat -> 240*Z.of_nat (widthR (2*t))<=p4 t.
Proof.
 intro H. unfold widthR. induction H;[change (p4 8) with 65536;lia|rewrite quad_step;lia].
Qed.
Theorem wide_words ka m f y :
 (8<=ka /\ 5<=m<=2*ka)%nat -> smallFactor m f ->
 15*Z.of_N y=smallA f+p4 ka*smallB f ->
 let h:=(ka+widthR m-1)%nat in let M:=(4^N.of_nat (S h))%N in
 (8*y<M)%N ->
 (y mod 256=189)%N /\ okW (lowW (y+3) h) /\ okW (lowW (M-(2*y+2)) h).
Proof.
 intros K (_ & [v D] & A & L & _) E h M V. set (t:=Nat.min (m+4) ka).
 assert (B:240*Z.of_nat (widthR m)<=p4 t) by (pose proof (min_room t ltac:(lia));unfold widthR in *;lia).
 assert (C:exists z,smallA f=275+p4 t*z).
 { exists (87*v*p4 (m+4-t)). unfold smallA. rewrite D.
   replace (p4 t*(87*v*p4 (m+4-t))) with (87*v*(p4 t*p4 (m+4-t))) by ring.
   rewrite <-quad_plus. replace (t+(m+4-t))%nat with (m+4)%nat by lia. ring. }
 destruct (two_words 6 t ka (widthR m) 275 3 0 (smallA f) (smallB f) y ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold widthR;lia) B
   C ltac:(intros [u X];unfold smallA in X;clear - X;lia) ltac:(lia) ltac:(lia) E V) as (Low & W & S0 & _).
 split;[|split;[exact W|exact S0]]. rewrite <-(N.add_0_r y). exact (proj1 (Low 4%nat 0%N ltac:(lia))).
Qed.
End lin3e514_wide.

Module lin3e531_accept.
Import lin3e9_inv lin3e481_width lin3e93_sweep.
Lemma mod_price x y h :
 0<=x -> x mod mZ h=Z.of_N y mod mZ h ->
 (y<4^N.of_nat (S h))%N ->
 (Z.to_N x mod 4^N.of_nat (S h)=y)%N.
Proof.
 intros X E B. apply N2Z.inj. rewrite N2Z.inj_mod,Z2N.id by exact X.
 rewrite <- (N.mod_small _ _ B) at 1.
 rewrite N2Z.inj_mod,radix_Z,p4_eq. exact E.
Qed.
End lin3e531_accept.

Module lin3e557_words.
Import lin3e35_kap lin3e508_dist lin3e35_hcr lin3e481_width lin3s7_blk lin3e510_spans lin3e93_sweep.
Definition fixedHit ka := (1279+3200*lK ka)%N.
Definition fixedWidth ka := (ka+7-1)%nat.
Lemma fixed_amount ka :
 (4<=ka)%nat -> 15*Z.of_N (fixedHit ka)=3185+p4 ka*16000.
Proof.
 intro K. pose proof (lK_Z ka ltac:(lia)) as E. rewrite <-p4_eq in E.
 unfold fixedHit. rewrite N2Z.inj_add,N2Z.inj_mul.
 change (Z.of_N 1279) with 1279. change (Z.of_N 3200) with 3200. lia.
Qed.
Lemma fixed_words ka :
 (4<=ka)%nat ->
 let y:=fixedHit ka in let h:=fixedWidth ka in let M:=(4^N.of_nat (S h))%N in
 let a:=(M-(2*y+2))%N in
 (8*y<M)%N /\ ((y+1) mod 4=0)%N /\ (a mod 1024=256)%N /\
 okW (lowW (y+1) h) /\ okW (lowW a h) /\ okW (lowW (a-12) h).
Proof.
 intro K0. assert (CA:(ka=4\/ka=5\/ka=6\/6<ka)%nat) by lia.
 destruct CA as [->|[->|[->|K]]];[vm_compute;repeat split;(reflexivity||discriminate)..|]. intros y h M a.
 pose proof (fixed_amount _ K0) as E. fold y in E.
 assert (U:(8*y<M)%N).
 { pose proof (quad_pos ka). apply N2Z.inj_lt. unfold M. rewrite N2Z.inj_mul,radix_Z. replace (S h) with (ka+7)%nat by (unfold h,fixedWidth;lia).
   rewrite quad_plus. change (p4 7) with 16384. change (Z.of_N 8) with 8. lia. }
 destruct (two_words 7 7 ka 7 3185 1 12 3185 16000 y ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change (p4 7) with 16384;lia)
   ltac:(exists 0;ring) ltac:(intros [v X];lia) ltac:(lia) ltac:(change (p4 7) with 16384;lia) E U) as (Low & W).
 split;[exact U|]. split;[exact (proj1 (Low 1%nat 1%N ltac:(lia)))|]. split;[exact (proj2 (Low 5%nat 0%N ltac:(lia)))|exact W].
Qed.
End lin3e557_words.

Module lin3ex6_clear.
Import Znumtheory lin3e93_sweep lin3e9_inv lin3e267_law lin3e269_low lin3e269_middle lin3e269_high lin3e508_dist.
Local Open Scope Z_scope.
Local Notation p4 := lin3e93_sweep.p4.
Definition wave ka B := (87+30*p4 ka)*B.
Definition fits (i t r:nat) (B:Z) : Prop :=
 (12<=t<=r)%nat /\ 1<=B /\ (p4 t | B) /\ 1048576*B<=p4 r /\ 1048576*Z.of_nat r<=p4 t /\ 1048576*powZ 10 i<=p4 t.
Definition signs (a d g:Z) : Prop := (1<=a<=16 /\ 0<=d<=88 /\ 1<=g<=16) \/ (-10<=a<= -1 /\ -44<=d<=0 /\ -2<=g<= -1).
Lemma p4_split a b : (a<=b)%nat -> p4 b=p4 a*p4 (b-a).
Proof. intro H. rewrite <-quad_plus. f_equal. lia. Qed.
Lemma mZ_p4 j : mZ j=p4 (S j).
Proof. unfold mZ. rewrite p4_eq. reflexivity. Qed.
Lemma ten_nine i : exists z, powZ 10 i=9*z+1.
Proof.
 induction i as [|i [z E]];[exists 0;reflexivity|]. rewrite powZ_S,E. exists (10*z+1). ring.
Qed.
Lemma ten_pos i : 1<=powZ 10 i.
Proof. pose proof (powZ_pos 10 i ltac:(lia)). lia. Qed.
Lemma gap_core N C q m low b : 0<N -> 9*N+C=q*m -> ~(9|C) -> -q<C -> C<=low -> 9*b+low<=q -> 0<q -> b<=N.
Proof.
 intros N0 E D Cl Cu Q Q0.
 assert (M:m<>0).
 { intros ->. apply D. exists (-N). lia. }
 assert (1<=m) by nia. nia.
Qed.
Lemma scaled lo hi a x : lo<=a<=hi -> 0<=x -> lo*x<=a*x<=hi*x.
Proof. intros [A B] X. split;apply Z.mul_le_mono_nonneg_r;assumption. Qed.
Theorem far_clear ka i t r B a d g j :
 (3<=ka)%nat -> (t<=ka)%nat -> fits i t r B -> signs a d g -> ~(3|a) -> (t<=S j)%nat -> (j<=ka+r)%nat ->
 clearance (a*target ka i+d+g*wave ka B) j.
Proof.
 intros K TK (Tr & B1 & [b Eb] & Br & Rt & It) Sg A3 J1 J2 n H. unfold wave in *. rewrite mZ_p4 in *.
 pose proof (target_value ka i K) as TV. change (powZ 4 ka) with (4^Z.of_nat ka) in TV. rewrite <-p4_eq in TV.
 destruct (ten_nine i) as [z Z0]. pose proof (ten_pos i) as T1. set (tau:=powZ 10 i) in *.
 assert (ND:forall w, ~(9 | a*(3880*tau-40)+9*d+9*w)).
 { intros w [y Y]. apply A3. rewrite Z0 in Y. exists (a-(y-d-w-3880*z*a-426*a)). lia. }
 set (N:=n*p4 (S j)-(a*target ka i+d+g*((87+30*p4 ka)*B))) in *.
 assert (N0:0<N) by (unfold N;clear - H;lia).
 enough (E:4*Z.of_nat j+4<=N) by (unfold N in E;clear - E;lia).
 assert (Ra:-10<=a<=16 /\ -2<=g<=16) by (unfold signs in Sg;clear - Sg;lia).
 assert (Sat:-10*tau<=a*tau<=16*tau) by (apply scaled;[exact (proj1 Ra)|clear - T1;lia]).
 assert (SgB:-2*B<=g*B<=16*B) by (apply scaled;[exact (proj2 Ra)|clear - B1;lia]).
 assert (Pos:(a<0 /\ -44<=d<=0 /\ g<0) \/ (0<a /\ 0<=d<=88 /\ 0<g)) by (unfold signs in Sg;clear - Sg;lia).
 assert (Pt:(a<0 /\ a*tau<= -tau /\ -44<=d<=0 /\ g*B<= -B) \/ (0<a /\ tau<=a*tau /\ 0<=d<=88 /\ B<=g*B)).
 { destruct Pos as [(A1 & A2 & A4)|(A1 & A2 & A4)];[left|right].
   - pose proof (scaled (-10) (-1) a tau ltac:(clear - Ra A1;lia) ltac:(clear - T1;lia)) as X1. pose proof (scaled (-2) (-1) g B ltac:(clear - Ra A4;lia) ltac:(clear - B1;lia)) as X2. clear - X1 X2 A1 A2. lia.
   - pose proof (scaled 1 16 a tau ltac:(clear - Ra A1;lia) ltac:(clear - T1;lia)) as X1. pose proof (scaled 1 16 g B ltac:(clear - Ra A4;lia) ltac:(clear - B1;lia)) as X2. clear - X1 X2 A1 A2. lia. }
 destruct (le_dec (S j) (2*r)) as [R|R].
 - set (q:=p4 t) in *.
   pose proof (p4_split t ka TK) as Eu. pose proof (p4_split t (S j) J1) as Ev. fold q in Eu,Ev.
   set (u:=p4 (ka-t)) in *. set (v:=p4 (S j-t)) in *.
   apply (gap_core N (a*(3880*tau-40)+9*d+9*0) q (9*n*v-19200*a*tau*u-9*g*(87+30*p4 ka)*b) (62080*tau+792)).
   + exact N0.
   + unfold N. rewrite Ev,Eb.
     transitivity (9*n*(q*v)-a*(9*target ka i+40)+3880*a*tau-9*(g*((87+30*p4 ka)*(b*q))));[ring|]. rewrite TV.
     replace (tau*(19200*p4 ka+3880)) with (19200*tau*(q*u)+3880*tau) by (rewrite <-Eu;ring). ring.
   + apply ND.
   + clear - Sat It Rt Tr Pt Ra T1. lia.
   + clear - Sat It Rt Tr Pt Ra T1. lia.
   + clear - It Rt R T1 Tr. lia.
   + clear - It T1. lia.
 - set (e:=Nat.min (S j) ka).
   assert (Ee:(r<=e /\ e<=S j /\ e<=ka /\ S j<=2*e+1)%nat) by (unfold e;lia).
   set (q:=p4 e) in *.
   pose proof (p4_split e ka ltac:(lia)) as Eu. pose proof (p4_split e (S j) ltac:(lia)) as Ev. fold q in Eu,Ev.
   set (u:=p4 (ka-e)) in *. set (v:=p4 (S j-e)) in *.
   pose proof (quad_le r e ltac:(lia)) as Q1. pose proof (quad_le t e ltac:(lia)) as Q2. fold q in Q1,Q2.
   pose proof (lin3e510_spans.scale_bound e ltac:(lia)) as Q3. fold q in Q3.
   apply (gap_core N (a*(3880*tau-40)+9*d+9*(87*g*B)) q (9*n*v-19200*a*tau*u-270*g*u*B) (62080*tau+792+12528*B)).
   + exact N0.
   + unfold N. rewrite Ev.
     transitivity (9*n*(q*v)-a*(9*target ka i+40)+3880*a*tau-270*(p4 ka*(g*B)));[ring|]. rewrite TV.
     replace (tau*(19200*p4 ka+3880)) with (19200*tau*(q*u)+3880*tau) by (rewrite <-Eu;ring). rewrite Eu. ring.
   + apply ND.
   + clear - Sat SgB It Rt Tr Pt Ra T1 Q1 Q2 Br B1. lia.
   + clear - Sat SgB It Rt Tr Pt Ra T1 Q1 Q2 Br B1. lia.
   + clear - It Rt Q1 Q2 Q3 T1 Br B1 Ee. lia.
   + clear - It T1 Q2. lia.
Qed.
Lemma low_part ka i t r B a d g j : fits i t r B -> (S j<=t)%nat ->
 clearance (a*target ka i+d) j -> clearance (a*target ka i+d+g*wave ka B) j.
Proof.
 intros (Tr & B1 & [b Eb] & _) J C n H.
 assert (E:exists z,g*wave ka B=z*mZ j).
 { exists (g*(87+30*p4 ka)*b*p4 (t-S j)). unfold wave. rewrite Eb,mZ_p4,(p4_split (S j) t J). ring. }
 destruct E as [z E]. rewrite E in *. specialize (C (n-z)). rewrite Z.mul_sub_distr_r in C. lia.
Qed.
Theorem own_clear ka i t r B a d g j :
 (3<=ka)%nat -> (t<=ka)%nat -> fits i t r B -> signs a d g -> ~(3|a) -> (j<=ka+r)%nat ->
 ((S j<=t)%nat -> clearance (a*target ka i+d) j) ->
 clearance (a*target ka i+d+g*wave ka B) j.
Proof.
 intros K TK F S0 A J L. destruct (le_dec (S j) t) as [X|X].
 - exact (low_part ka i t r B a d g j F X (L X)).
 - exact (far_clear ka i t r B a d g j K TK F S0 A ltac:(lia) J).
Qed.
End lin3ex6_clear.

Module lin3e597_fixed.
Import lin3e508_dist lin3s7_blk Znumtheory lin3e510_spans lin3e93_sweep.
Local Open Scope Z_scope.
Lemma regular_frozen_words k y :
 (6<=k)%nat -> 15*Z.of_N y=323285+p4 k*1600000 ->
 let h:=(k+15-1)%nat in let M:=(4^N.of_nat (S h))%N in
 let a:=(M-(2*y+2))%N in
 (8*y<M)%N ->
 ((y+1) mod 64=28)%N /\ (a mod 4=0)%N /\
 okW (lowW (y+5) h) /\ okW (lowW a h) /\ okW (lowW (a-4) h).
Proof.
 intro K0. destruct (Nat.eq_dec k 6) as [->|N6];[intro E;change (p4 6) with 4096 in E;assert (E1:y=436928219%N) by lia;clear -E1;subst y;vm_compute;intros _;repeat split;(reflexivity||discriminate||lia||idtac)|]. intros E h M a U.
 destruct (two_words 11 11 (k+4) 11 323285 5 4 323285 6250 y ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change (p4 11) with 4194304;lia)
   ltac:(exists 0;ring) ltac:(intros [v X];lia) ltac:(lia) ltac:(change (p4 11) with 4194304;lia)
   ltac:(rewrite quad_plus;change (p4 4) with 256;lia)) as (Low & W);replace (k+4+11-1)%nat with (k+15-1)%nat in * by lia;[exact U|].
 split;[exact (proj1 (Low 3%nat 1%N ltac:(lia)))|]. split;[exact (proj2 (Low 1%nat 0%N ltac:(lia)))|exact W].
Qed.
End lin3e597_fixed.
