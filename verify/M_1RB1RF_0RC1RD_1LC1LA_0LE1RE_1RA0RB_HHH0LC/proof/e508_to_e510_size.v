(* 7 former files, each a module of its old name. *)
From Coq Require Znumtheory.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import lin3e9_inv e22_aend_to_aend c4_to_r14_win e28_to_e28_merge e35_to_e702_origin e83_to_e105_model e89_to_e493_accept e9_to_e16_pi.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e508_dist.
Import lin3b1_jump lin3s7_blk lin3r20_jumpc lin3e35_hcr lin3e93_sweep.
Import lin3e9_inv.
Lemma radix_Z k : Z.of_N (4^N.of_nat k)=p4 k.
Proof.
 rewrite N2Z.inj_pow,p4_eq.
 replace (Z.of_N (N.of_nat k)) with (Z.of_nat k) by lia. reflexivity.
Qed.
Lemma quad_pos w : 0<p4 w.
Proof. rewrite p4_eq. apply Z.pow_pos_nonneg;lia. Qed.
Lemma quad_step w : p4 (S w)=4*p4 w.
Proof. rewrite !p4_eq,Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.
Lemma quad_plus a b : p4 (a+b)=p4 a*p4 b.
Proof. rewrite !p4_eq,Nat2Z.inj_add,Z.pow_add_r by lia. reflexivity. Qed.
Lemma quad_le a b : (a<=b)%nat -> p4 a<=p4 b.
Proof. intro H. rewrite !p4_eq. apply Z.pow_le_mono_r;lia. Qed.
Lemma p4_split a b : (a<=b)%nat -> p4 b=p4 a*p4 (b-a).
Proof. intro H. rewrite <-quad_plus. f_equal. lia. Qed.
Lemma p4_div a b : (a<=b)%nat -> (p4 a | p4 b).
Proof. intro H. rewrite (p4_split a b H). apply Z.divide_factor_l. Qed.
Lemma mZ_p4 j : mZ j=p4 (S j).
Proof. unfold mZ. rewrite p4_eq. reflexivity. Qed.

Definition clearance (x:Z) j :=
 forall n, x<n*mZ j -> x+4*Z.of_nat j+4<=n*mZ j.
Lemma shift_clearance x y j : clearance x j -> (mZ j | y) -> clearance (x+y) j.
Proof.
 intros C [z ->] n H. specialize (C (n-z)). rewrite Z.mul_sub_distr_r in C. lia.
Qed.
(* If p*x is congruent to c mod q, the gap D to any higher
   multiple of q satisfies p*D+c = m*q. Excluding m<=0 leaves
   D >= (q-c)/p. We use p=15 at the root and p=9 at later rows. *)
Lemma gap_core x j p c q : 0<p -> 0<q -> (q|mZ j) -> (q|p*x-c) ->
 (0<=c \/ ~(p|c)) -> -q<=c -> p*(4*Z.of_nat j+4)+c<=q -> clearance x j.
Proof.
 intros P Q [r R] [s S0] C L U n H. set (D:=n*mZ j-x).
 assert (A:0<D) by (unfold D;lia).
 assert (E:p*D+c=(p*n*r-s)*q) by (unfold D;rewrite R;nia).
 assert (M:p*n*r-s<>0).
 { intros Z0. rewrite Z0 in E. destruct C as [C|C];[nia|].
   apply C. exists (-D). nia. }
 assert (1<=p*n*r-s) by nia.
 assert (4*Z.of_nat j+4<=D) by nia. unfold D in *. lia.
Qed.

(* At length i the digit correction sD is at most 4i.  By
   3·valW = Tv+sD and 3·LpN = 4^(i+1)-1, this much clearance
   from the next power of four suffices at every new suffix. *)
Lemma room_bound y i : clearance (Z.of_N y) i -> (valW (lowW y i)<LpN i)%N.
Proof.
 intro H. set (x:=Z.of_N y) in *.
 pose proof (mZ_pos i) as P. pose proof (Z.div_mod x (mZ i) ltac:(lia)) as D.
 rewrite Z.mul_comm in D. specialize (H (x/mZ i+1)). rewrite Z.mul_add_distr_r in H.
 unfold mZ,x in *. pose proof (pow4_L i) as Q.
 pose proof (T_rel (lowW y i)) as E.
 pose proof (proj2 (lin3r14_win.sD_NF_bnd _ (NF_lowW y i))) as B.
 rewrite lowW_length in B.
 pose proof (f_equal Z.of_N (Tv_lowW y i)) as V.
 rewrite N2Z.inj_mod,N2Z.inj_pow,nat_N_Z in V.
 change (Z.of_N 4) with 4 in V. lia.
Qed.

Lemma room_ok y b h : okW (lowW y b) ->
 (forall i, (b<i<=h)%nat -> clearance (Z.of_N y) i) -> okW (lowW y h).
Proof.
 intros O. induction h as [|h IH];[exact (fun _=>I)|]. intro R.
 destruct (le_dec (S h) b) as [L|L].
 - exact (lin3e22_climb.short_word b _ y L O).
 - pose proof (room_bound y _ (R (S h) ltac:(lia))) as V.
   rewrite LpN_S in V. cbn [lowW valW] in V. rewrite lowW_length in V.
   cbn [lowW okW]. split;[apply IH;intros i J;apply R;lia|].
   rewrite lowW_length. unfold pairOf in *. repeat destruct (_ =? _)%N;try exact I.
   cbn [offp] in V. lia.
Qed.
End lin3e508_dist.

Module lin3e508_bound.
Import lin3e93_sweep lin3e508_dist.
Definition residue15 y e x := exists z, 15*Z.of_N y=x+p4 e*z.
Lemma shrink15 y e f x a : (e<=f)%nat ->
 residue15 y f (x+p4 e*a) -> residue15 y e x.
Proof.
 intros E [z H]. exists (a+p4 (f-e)*z).
 replace (p4 f) with (p4 e*p4 (f-e)) in H
   by (rewrite <-quad_plus;f_equal;lia).
 rewrite H. ring.
Qed.
Lemma keep15 y e f x : (e<=f)%nat -> residue15 y f x -> residue15 y e x.
Proof.
 intros E H. apply (shrink15 y e f x 0 E). rewrite Z.mul_0_r,Z.add_0_r. exact H.
Qed.
End lin3e508_bound.

Module lin3e508_size.
Import lin3e35_kap lin3e35_hcr lin3e508_dist lin3e83_law lin3e92_crossz lin3e93_sweep.
Definition factorY m j := 1479*1021^Z.of_nat (j-2)*p4 (2*m+5).
Lemma splitY ka i m j : (2<=j)%nat -> (i=m+2*j)%nat ->
 Yq ka i j=(87+30*p4 ka)*factorY m j.
Proof.
 intros J I. unfold Yq,cqK,lin3e83_law.uK,factorY.
 rewrite p2_pow,!p4_eq.
 replace (4*Z.of_nat i-6-8*Z.of_nat (j-2)) with (2*Z.of_nat (2*m+5)) by lia.
 rewrite Z.pow_mul_r by lia. change (2^2) with 4. ring.
Qed.
(* The powers in factorY need 2m+5 digits for the trailing zeroes
   and at most 5(j-2) for 1021^(j-2). Fourteen more cover 65536*1479. *)
Lemma factor_size m j r : (2<=j /\ 2*m+5*j+9<=r)%nat ->
 1<=factorY m j /\ 65536*factorY m j<=p4 r.
Proof.
 intro J. unfold factorY.
 pose proof (Z.pow_pos_nonneg 1021 (Z.of_nat (j-2)) ltac:(lia) ltac:(lia)).
 pose proof (quad_pos (2*m+5)).
 split;[nia|].
 assert (B:1021^Z.of_nat (j-2)<=p4 (5*(j-2))).
 { rewrite p4_eq,Nat2Z.inj_mul,Z.pow_mul_r by lia. apply Z.pow_le_mono_l;lia. }
 apply Z.le_trans with (p4 (14+5*(j-2)+(2*m+5))).
 - rewrite (quad_plus (14+5*(j-2))), (quad_plus 14). change (p4 14) with 268435456. nia.
 - apply quad_le. lia.
Qed.
Lemma factor_fits ka m j : (2<=j<=2*m+1)%nat ->
 let x:=factorY m j in let a:=87*x-32 in let b:=30*x+320 in
 let r:=(12*m+14)%nat in
 0<=a /\ 2*a<=p4 r /\ 0<=a+p4 ka*b /\ 2*(a+p4 ka*b)<=p4 (ka+r).
Proof.
 intros J x a b r. destruct (factor_size m j r ltac:(unfold r;lia)) as [A B]. fold x in A,B.
 pose proof (quad_pos ka). rewrite quad_plus. unfold a,b. repeat split;nia.
Qed.
Lemma shift_bound m : (2<=m)%nat -> 240*Z.of_nat (12*m+14)<=p4 (2*m+3).
Proof.
 intro M. induction M as [|m M IH].
 - change (p4 (2*2+3)) with 16384. lia.
 - replace (2*S m+3)%nat with (S (S (2*m+3))) by lia. rewrite !quad_step. lia.
Qed.
Lemma full_bound ka r : (1<=ka)%nat -> (6<=r)%nat ->
 120*Z.of_nat (2+(PK ka-1))<=p4 (ka+r).
Proof.
 intros K R. rewrite quad_plus. pose proof (quad_le 6 r R) as H. change (p4 6) with 4096 in H.
 pose proof (quad_pos ka). pose proof (pK_l ka).
 pose proof (lK_Z ka K) as E. rewrite <-p4_eq in E.
 unfold PK,pK in *. nia.
Qed.
End lin3e508_size.

Module lin3e510_size.
Import lin3e35_kap lin3e35_hcr lin3e508_dist lin3e508_size lin3e93_sweep.
(* The same divisibility and clearance are preserved through the
   three marker levels. A multiplier of at most 4^a costs a digits. *)
Definition weighted t r w := (15|w) /\ (p4 t|w) /\ 0<=w /\ 65536*w<=p4 r.
Lemma weight_mul t r a w m t' r' :
 weighted t r w -> 1<=m<=p4 a -> (t'<=t /\ r+a<=r')%nat -> weighted t' r' (m*w).
Proof.
 intros (D & F & L & U) M [T R]. split;[apply Z.divide_mul_r;assumption|]. split.
 - apply Z.divide_mul_r. eapply Z.divide_trans;[|exact F].
   exists (p4 (t-t')). rewrite <-quad_plus. f_equal. lia.
 - split;[nia|]. eapply Z.le_trans;[|exact (quad_le _ _ R)]. rewrite quad_plus.
   replace (65536*(m*w)) with ((65536*w)*m) by ring. apply Z.mul_le_mono_nonneg;lia.
Qed.
Lemma weight_pow t r a w m j r' :
 weighted t r w -> 1<=m<=p4 a -> (r+a*j<=r')%nat -> weighted t r' (m^Z.of_nat j*w).
Proof.
 intros W M R. apply (weight_mul t r (a*j));[exact W| |lia].
 split;[pose proof (Z.pow_pos_nonneg m (Z.of_nat j) ltac:(lia) ltac:(lia));lia|].
 rewrite p4_eq,Nat2Z.inj_mul,Z.pow_mul_r by lia. apply Z.pow_le_mono_l;rewrite <-p4_eq;lia.
Qed.
Lemma initial_weight m j t r :
 (2<=j /\ t<=2*m+5 /\ 2*m+5*j+28<=r)%nat ->
 weighted t r (273537564925*factorY m j).
Proof.
 intros H. destruct (factor_size m j (r-19) ltac:(lia)) as [L U].
 split;[exists (54707512985*493*1021^Z.of_nat (j-2)*p4 (2*m+5));unfold factorY;ring|].
 split.
 - apply Z.divide_mul_r. unfold factorY. apply Z.divide_mul_r.
   exists (p4 (2*m+5-t)). rewrite <-quad_plus. f_equal. lia.
 - replace r with (19+(r-19))%nat at 1 by lia. rewrite quad_plus. change (p4 19) with 274877906944. lia.
Qed.
Definition smallA f := 275+87*f.
Definition smallB f := 1600+30*f.
Definition widthR m := (8*m+24)%nat.
Definition smallFactor m f :=
 (5|f) /\ (p4 (m+4)|f) /\ 275<=smallA f /\ 32*smallA f<=p4 (widthR m) /\
 3200<=smallB f /\ 32*smallB f<=p4 (widthR m).
(* At m=2 there are nine trailing zero digits. This covers the same
   minimum width as m=5, so the first climb needs no separate word. *)
Lemma room_a m j : (1<=j<=m)%nat -> (2<=m)%nat ->
 smallFactor (Nat.max 5 m) (1025*factorY m (S j)).
Proof.
 intros J M. set (h:=Nat.max 5 m).
 destruct (factor_size m (S j) (8*h+12) ltac:(unfold h;lia)) as [F B].
 split;[exists (205*factorY m (S j));ring|]. split.
 - exists (1025*1479*1021^Z.of_nat (S j-2)*p4 (2*m+5-(h+4))).
   unfold factorY. replace (2*m+5)%nat with (h+4+(2*m+5-(h+4)))%nat at 1 by (unfold h;lia).
   rewrite (quad_plus (h+4)). ring.
 - unfold widthR,smallA,smallB. replace (8*h+24)%nat with (8*h+12+12)%nat by lia.
   rewrite (quad_plus (8*h+12)). change (p4 12) with 16777216. lia.
Qed.
End lin3e510_size.

Module lin3e493_match.
Import Znumtheory lin3e9_inv lin3e92_crossz.
Local Open Scope Z_scope.
Lemma cancel15 h x y z : 15*(x-y)=z*mZ h -> y mod mZ h=x mod mZ h.
Proof.
 intro H. apply div_mod_eq;[apply mZ_pos| |apply Z.mod_mod;pose proof (mZ_pos h);lia].
 rewrite (Z.mod_eq x (mZ h) ltac:(pose proof (mZ_pos h);lia)).
 replace (y-(x-mZ h*(x/mZ h))) with (-(x-y)+(x/mZ h)*mZ h) by ring.
 apply Z.divide_add_r;[apply Z.divide_opp_r|apply Z.divide_factor_r].
 apply (Gauss _ 3);[|apply mZ_rp3]. apply (Gauss _ 5);[|apply mZ_rp5].
 exists z. lia.
Qed.
End lin3e493_match.

Module lin3e510_spans.
Import lin3e508_dist lin3s7_blk lin3r20_jumpc lin3e508_bound lin3e93_sweep.
Lemma large_step y i e c : (e<=S i)%nat -> 120*Z.of_nat (S i)<=p4 e ->
 residue15 y e c -> (0<=c \/ ~ (15|c)) -> -p4 e<=c -> 2*c<=p4 e ->
 clearance (Z.of_N y) i.
Proof.
 intros U P [z H] B A C. apply (gap_core _ _ 15 c (p4 e));try assumption;try lia.
 - rewrite mZ_p4. exact (p4_div _ _ U).
 - exists z. rewrite H. ring.
Qed.
Lemma scale_bound e : (6<=e)%nat -> 240*Z.of_nat e<=p4 e.
Proof. intro H. induction H;[change (p4 6) with 4096;lia|rewrite quad_step;lia]. Qed.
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
(* Check the distance at s directly. This lets c reach as far as the
   next radix threshold, so even a short fixed window can use this seed. *)
Definition seedFits s c :=
 (negb (c mod 15 =? 0) && (-p4 (S s)<=?c) && (2*c<=?p4 (S s)) &&
  (p4 s<=?5*(p4 s-Z.of_N (lowest s c))) && okb (lowW (lowest s c) (s-1)))%bool.
(* The seed distance is at least 4^s/5 by direct evaluation. At t
   the general estimate gives 4^t/30. Either can pay through width 2r,
   after which the residue at ka takes over. *)
Definition seedRoom s t r := 40*Z.of_nat r<=p4 s \/ 240*Z.of_nat r<=p4 t.
Theorem one_credit y s t ka r c a :
 seedFits s c=true -> (6<=s<=t)%nat -> (t<=r)%nat -> seedRoom s t r ->
 residue15 y t c -> (0<=a \/ ~ (15|a)) -> -p4 r<=a -> 2*a<=p4 r -> residue15 y ka a ->
 okW (lowW y (ka+r-1)).
Proof.
 unfold seedFits. rewrite !andb_true_iff,negb_true_iff,Z.eqb_neq,!Z.leb_le.
 intros ((((N & L0) & U0) & D0) & O) K T B X A L U Y.
 apply (room_ok y (s-1)).
 { rewrite lowW_mod. replace (S (s-1)) with s by lia.
   rewrite (lowest_eq y t c s X) by lia. exact (okb_ok _ O). }
 intros i [J0 I]. destruct (le_dec (S i) (2*r)) as [J|J].
 - unfold seedRoom in B. destruct (Z_le_dec (40*Z.of_nat r) (p4 s)) as [D1|D1].
   { intros n H. rewrite mZ_p4,(p4_split s (S i) ltac:(lia)) in H |- *.
     pose proof (quad_pos s) as P.
     pose proof (Z.div_lt_upper_bound (Z.of_N y) (p4 s) (n*p4 (S i-s)) P ltac:(nia)) as V.
     rewrite <-(lowest_eq y t c s X ltac:(lia)),N2Z.inj_mod,radix_Z,Z.mod_eq in D0 by lia. nia. }
   assert (s<>t) by (intro Q;rewrite Q in D1,B;lia).
   set (e:=Nat.min (S i) t).
   assert (M:120*Z.of_nat (S i)<=p4 e).
   { destruct (le_dec (S i) t).
     - unfold e. rewrite Nat.min_l by lia. pose proof (scale_bound (S i) ltac:(lia));lia.
     - unfold e. rewrite Nat.min_r by lia. lia. }
   pose proof (quad_le (S s) e ltac:(lia)).
   apply (large_step y i e c);try lia.
   + exact (keep15 _ e t _ ltac:(lia) X).
   + right. intro D. apply N. exact (proj2 (Z.mod_divide c 15 ltac:(lia)) D).
 - set (e:=Nat.min (S i) ka).
   pose proof (quad_le r e ltac:(lia)).
   pose proof (scale_bound e ltac:(lia)).
   apply (large_step y i e a);try assumption;try lia.
   exact (keep15 _ e ka _ ltac:(lia) Y).
Qed.
Import lin3e35_kap lin3e35_hcr lin3e9_unit lin3e9_inv.
(* Every contact has low amount 15*y = (c+87*w) + 4^k*(g+30*w).
   The high constant g contributes b extra zeroes, so the seed can
   extend past k when w vanishes in this window. *)
Definition priceSeeds s b c g e :=
 ((6<=?s)%nat && (e<=?12)%N && (0<=?c) && negb (c mod 3=?0) &&
  ((c+g) mod 15=?0) && (g mod 5=?0) && (g mod p4 b=?0) &&
  seedFits s (c+15*Z.of_N e) && seedFits s (-2*c-30))%bool.
Definition contactFit s b c g k t r w :=
 (s<=t<=k+b /\ t<=r /\ 7<=r<=100*k)%nat /\
 seedRoom s t r /\ (5|w) /\ (p4 t|w) /\
 0<=w /\ 4*(c+87*w)<=p4 r /\ g+30*w<=p4 r.
(* When all of x vanishes in the shorter window use w=0. Otherwise
   keep x and its first l-d zeroes. The longer width r is then at most
   100*(l-d), so these zeroes alone provide the required clearance. *)
Definition contactWidth k l d r := if Nat.leb (k+d) l then d else r.
Lemma wide_credit t r : (10<=t /\ r<=100*t)%nat -> 240*Z.of_nat r<=p4 t.
Proof.
 intros [T R]. assert (V:24000*Z.of_nat t<=p4 t).
 { clear R. induction T;[change (p4 10) with 1048576;lia|rewrite quad_step;lia]. }
 lia.
Qed.
Lemma length_bound k r : (4<=k /\ 7<=r<=100*k)%nat -> (3*(k+r)+6<=P0K k)%nat.
Proof.
 intros [K R]. assert (L:64*Z.of_nat k<=p4 k).
 { clear R. induction K;[change (p4 4) with 256;lia|rewrite quad_step;lia]. }
 pose proof (lK_Z k ltac:(lia)) as Z. rewrite <-p4_eq in Z. unfold P0K;lia.
Qed.
Lemma contact_amount k c g w :
 (1<=k)%nat -> (c+g) mod 15=0 -> g mod 5=0 -> (5|w) ->
 exists x, 15*x=c+87*w+p4 k*(g+30*w).
Proof.
 intros K C G [u W]. pose proof (lK_Z k K) as L. rewrite <-p4_eq in L.
 apply Z.div_exact in C,G;try lia.
 exists ((c+g)/15+(g/5)*Z.of_N (lK k)+29*u+2*w*p4 k).
 rewrite W. ring_simplify. nia.
Qed.
Lemma contact_seed y t k b c g w :
 (t<=k+b)%nat -> g mod p4 b=0 -> (p4 t|w) ->
 15*Z.of_N y=c+87*w+p4 k*(g+30*w) -> residue15 y t c.
Proof.
 intros T G [v W] E. apply Z.mod_divide in G;[|pose proof (quad_pos b);lia].
 destruct G as [u G]. exists ((87+30*p4 k)*v+p4 (k+b-t)*u).
 replace (p4 t*((87+30*p4 k)*v+p4 (k+b-t)*u)) with
    ((87+30*p4 k)*v*p4 t+p4 (t+(k+b-t))*u) by (rewrite quad_plus;ring).
 replace (t+(k+b-t))%nat with (k+b)%nat by lia. rewrite E,G,W,quad_plus. ring.
Qed.

Definition paid_words c e n j h y :=
 let M:=(4^N.of_nat (S h))%N in let a:=(M-(2*y+2))%N in
 (4<=h /\ 2*j+h+2<=n)%nat /\
 (8*N.of_nat n+7<=4^N.of_nat j /\ 4*N.of_nat n+7<=y /\ 8*y<M)%N /\
 (forall i d, (i<=6)%nat -> ((y+d) mod 4^N.of_nat i)%N=lowest i (c+15*Z.of_N d) /\
    (a mod 4^N.of_nat i)%N=lowest i (-2*c-30)) /\
 okW (lowW (y+e) h) /\ okW (lowW a h).

(* The same bounds pay for the window, its digits and the two words
   left by the contact. The low digit tests vary with the caller. *)
Theorem two_words k t r w s b c g e n j :
 priceSeeds s b c g e=true -> (4<=k)%nat -> contactFit s b c g k t r w ->
 (P0K k<=n /\ 1<=j<=k+r-1)%nat ->
 8*Z.of_nat n+7<=p4 j -> 60*Z.of_nat n+105<=p4 k*(g+30*w) ->
 let h:=(k+r-1)%nat in
 exists y:N, 15*Z.of_N y=c+87*w+p4 k*(g+30*w) /\
 (2*S (h+2)<=P0K k)%nat /\ paid_words c e n j h y.
Proof.
 intro F. unfold priceSeeds in F. rewrite !andb_true_iff,Nat.leb_le,!N.leb_le,Z.leb_le,negb_true_iff,Z.eqb_neq,!Z.eqb_eq in F.
 destruct F as ((((((((S6 & Ef) & C) & Nc) & Cg) & G5) & Gb) & F1) & F2).
 intros K ((Tk & T & Rk) & V & D & D0 & W0 & U & B0) (N0 & J) Q Pay h. set (M:=(4^N.of_nat (S h))%N).
 pose proof (quad_pos k) as P.
 assert (R:4096<=p4 r) by exact (quad_le 6 r ltac:(lia)).
 assert (M0:Z.of_N M=p4 k*p4 r).
 { unfold M. rewrite radix_Z,<-quad_plus. f_equal. unfold h;lia. }
 destruct (contact_amount k c g w ltac:(lia) Cg G5 D) as [x E].
 assert (Lx:4*Z.of_nat n+7<=x) by (clear - E C W0 Pay;lia).
 set (y:=Z.to_N x). replace x with (Z.of_N y) in E,Lx by (unfold y; rewrite Z2N.id by lia;reflexivity).
 assert (H0:residue15 y t c) by exact (contact_seed y t k b c g w (proj2 Tk) Gb D0 E).
 set (A:=c+87*w) in *. set (B:=g+30*w) in *.
 assert (W:(8*y<M)%N) by (clear - M0 E U B0 P R;nia).
 exists y. split;[exact E|]. unfold paid_words. fold M. set (a:=(M-(2*y+2))%N).
 pose proof (length_bound k r (conj K Rk)) as Len.
 split;[unfold h;lia|]. split;[unfold h in *;lia|]. split.
 { split;[apply N2Z.inj_le;rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z,radix_Z;exact Q|].
   split;[clear - Lx;lia|exact W]. }
 assert (N:~(15|A)).
 { intros [v H]. apply Nc. unfold A in H. rewrite Z.mod_eq by lia. clear - H. lia. }
 assert (L:0<=A) by (unfold A;clear - C W0;lia).
 clear - E H0 N L U M0 W F1 F2 Ef S6 Tk T V R P.
 assert (S0:(6<=s<=t)%nat) by lia.
 assert (AU:Z.of_N a=Z.of_N M-(2*Z.of_N y+2)).
 { unfold a. rewrite N2Z.inj_sub by lia. rewrite N2Z.inj_add,N2Z.inj_mul. reflexivity. }
 assert (H:residue15 y k A) by (exists B;exact E).
 assert (X:residue15 a k (-2*A-30)).
 { exists (15*p4 r-2*B). rewrite AU,M0. ring_simplify. clear - E;lia. }
 assert (X0:residue15 a t (-2*c-30)).
 { destruct H0 as [z E0]. exists (15*p4 k*p4 (r-t)-2*z). rewrite AU,M0.
   replace (p4 r) with (p4 t*p4 (r-t)) by (rewrite <-quad_plus;f_equal;lia).
   ring_simplify. clear - E0. lia. }
 assert (Add:forall k x,residue15 y k x -> residue15 (y+e) k (x+15*Z.of_N e)).
 { intros u x0 [z Z0]. exists z. rewrite N2Z.inj_add. lia. }
 split;[|split].
 - intros i d I. split;[|apply (lowest_eq a t _ i X0);lia].
   apply (lowest_eq _ t _ i);[|lia]. destruct H0 as [z Z0]. exists z. rewrite N2Z.inj_add. lia.
 - apply (one_credit _ s t k r _ (A+15*Z.of_N e) F1 S0 T V (Add _ _ H0));[left;lia|lia|lia|exact (Add _ _ H)].
 - apply (one_credit _ s t k r _ (-2*A-30) F2 S0 T V X0);[|lia|lia|exact X].
   right. intros [v F]. apply N. exists (8*(-v-2)-A). lia.
Qed.

End lin3e510_spans.

Module lin3e511_top.
Import lin3e510_size lin3e508_dist lin3s7_blk lin3e508_bound lin3e510_spans lin3e93_sweep lin3e35_hcr lin3e35_kap.
(* The marker displacement at the root has coefficients 640 and 3200.
   Six known digits give its ending and the initial clearance. *)
Theorem marker_number t ka r w :
 (6<=t<=ka+3)%nat -> (t<=r)%nat -> 240*Z.of_nat r<=p4 t -> weighted t r w ->
 exists x:N, 15*Z.of_N x=640+87*w+p4 ka*(3200+30*w) /\ 4*Z.of_N x+4<p4 (ka+r-1) /\
   (x mod 256=128)%N /\ okW (lowW x (ka+r-1)).
Proof.
 intros T R B ([a E] & D & L & U). pose proof (quad_pos ka) as Q.
 destruct (contact_amount ka 640 3200 w ltac:(lia) eq_refl eq_refl ltac:(exists (3*a);lia)) as [x A].
 assert (X:Z.of_N (Z.to_N x)=x) by (rewrite Z2N.id by (clear - A Q L;nia);reflexivity).
 assert (Y:residue15 (Z.to_N x) t 640).
 { apply (contact_seed _ t ka 3 640 3200 w);[lia|reflexivity|exact D|rewrite X;exact A]. }
 pose proof (quad_le 6 r ltac:(lia)) as D6. change (p4 6) with 4096 in D6.
 exists (Z.to_N x). rewrite X. split;[exact A|]. split;[|split].
 - assert (M:p4 ka*p4 r=4*p4 (ka+r-1)) by (rewrite <-quad_plus,<-quad_step;f_equal;lia).
   pose proof (quad_le 3 ka ltac:(lia)) as D3. change (p4 3) with 64 in D3.
   assert (V:4096*p4 ka<=p4 ka*p4 r) by (rewrite (Z.mul_comm 4096);apply Z.mul_le_mono_nonneg_l;lia).
   assert (W:65536*w*p4 ka<=p4 ka*p4 r) by (rewrite (Z.mul_comm (p4 ka));apply Z.mul_le_mono_nonneg_r;lia).
   assert (J:64*w<=p4 ka*w) by (apply Z.mul_le_mono_nonneg_r;lia).
   clear - A M V W J D3 L. lia.
 - exact (lowest_eq _ _ _ 4 Y ltac:(lia)).
 - apply (one_credit _ 6 t ka r 640 (640+87*w) eq_refl ltac:(lia) R (or_intror B) Y).
   + left. lia.
   + lia.
   + lia.
   + exists (3200+30*w). rewrite X. exact A.
Qed.
End lin3e511_top.
