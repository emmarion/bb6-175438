(* lin3xu2_seek: ONE ROUND of the cascade, for a register of any size q = r + t behind t absorbed train markers (lin3e775_clock.seek_run is r = p).
   seek_low: from `pos` (register with the lower head digit) the register absorbs markers while its value is nonnegative and then drops the marker v: `freshAt`.
   wrap: from `freshAt` with a value too low for the shorter child, the full word runs down to the lower head digit: `pos` one size smaller, value T + 2 4^(q+1), label 6L_q + 2 + ...
   next_drop: both together: from one dropped marker to the next. *)
From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3d25_train lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e774_switch lin3e35_hcr lin3e35_kap lin3e35_cst lin3e774_residue lin3e774_clock lin3e774_land lin3e775_drop lin3e775_base lin3e775_mark lin3e775_clock lin3e777_clock lin3xu2_seed.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.

Definition halted p h x r n T v :=
 let t:=(p-n)%nat in let q:=(r+t)%nat in
 (h<n<=p)%nat /\ track p x t n T /\ T< -marginSize p /\ 6<=v /\ 6<=reserve q T /\
 aim (childWord q) (Z.to_N (reserve q T))=T+scale (S q).
Lemma reserve_big p q T : (q<=2*p)%nat -> T< -marginSize p -> 6<=reserve q T.
Proof. intros H N0. pose proof (kapG_le 3 q). unfold reserve. unfold marginSize in N0. lia. Qed.
Theorem seek_low p h x r :
 digits p h x -> (0<=x -> good p h x) -> (h<r<=p)%nat ->
 forall n t q a b G,
 let T:=lowAim q a G in
 track p x t n T -> q=(r+t)%nat -> (h<n)%nat -> T<scale (S (S q)) ->
 (a<=LpN (S q))%N -> (6<=G)%N -> (0<=T -> (2<=a)%N) ->
 let '(u,Y,v):=seek n T (label a b) in
 halted p h x r u Y v /\
 forall l rr,pos q a b G n l rr -[tm]->* freshAt (r+(p-u)) u Y v l rr.
Proof.
 intros D Good R0. pose proof (proj1 D) as Size.
 induction n as [|n IH];intros t q a b G T C Q H Cap B F I;[lia|].
 pose proof (proj1 (proj1 C)) as Sum.
 cbn [seek]. destruct (Z.ltb_spec T 0) as [Neg|A].
 - pose proof (far_enough _ _ _ _ _ _ D (proj1 C) ltac:(lia) Neg) as N0.
   pose proof (reserve_big p q T ltac:(lia) N0) as Rs.
   replace (p-S n)%nat with t by lia. split.
   + unfold halted. replace (p-S n)%nat with t by lia. replace (r+t)%nat with q by lia.
     split;[lia|]. split;[exact C|]. split;[exact N0|]. split;[unfold label;lia|]. split;[exact Rs|].
     apply child_shift;lia.
   + replace (r+t)%nat with q by lia. exact (low_descent q a b G (S n) ltac:(lia) ltac:(lia) F ltac:(fold T;lia)).
 - pose proof (clock_left _ _ _ _ _ _ D (proj1 C) A) as [J Left].
   destruct (land_narrow p h x t (S n) (S q) T D Good (proj1 C) ltac:(lia) (conj A Cap)) as (w & Hit).
   destruct (low_mark q n a b G w ltac:(lia) ltac:(lia) (conj (I A) B) F Hit)
      as (i & j & R & E & Pay & Run). fold T in E,Pay.
   assert (C1:track p x (S t) n (lowAim (S q) i (nextG n))).
   { rewrite E. exact (track_next _ _ _ _ _ C). }
   assert (F1:(6<=nextG n)%N) by (unfold nextG;pose proof (LpN_ge5 n ltac:(lia));lia).
   pose proof (IH (S t) (S q) i j (nextG n) C1 ltac:(lia) ltac:(lia)
      ltac:(rewrite E,(scaleS (S (S q)));pose proof (scale_pos (S n));lia) (proj2 R) F1 (fun _=>proj1 R)) as Z.
   cbv zeta in Z. rewrite E,Pay in Z.
   destruct (seek n (4*T-2*scale (S n)) (label a b+3*T)) as [[u Y] v].
   destruct Z as [Cert Path]. split;[exact Cert|].
   intros l rr. exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ (Run l rr)) (Path l rr)).
Qed.

(* the label a full word will have when it has run down to the lower head digit *)
Definition fullLabel M w (c:N) := 6+3*(Z.of_N (idx w)+Z.of_N (LpN M)+1)+Z.of_N c.
Definition fullAt w c G n l rr :=
 cfgR l (N.to_nat c) (reg true w) (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN n)) rr).
Lemma wrap_now p M w G c n : (2<=M<=2*p)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 aim w G< -marginSize p ->
 exists a b g,(2<=a<=LpN M)%N /\ (6<=g)%N /\ lowAim (M-1) a g=aim w G+scale (S M) /\ label a b=fullLabel M w c /\
 forall l rr,fullAt w c G n l rr -[tm]->* pos (M-1) a b g n l rr.
Proof.
 intros Big K L I H Neg. unfold marginSize in Neg.
 destruct (switch_run M w G ltac:(lia) K L I H ltac:(lia)) as (D & U & _ & Jump).
 destruct (top_ok M ltac:(lia)) as (Kw & Lw & X & Iw).
 destruct M as [|q];[lia|]. replace (S q-1)%nat with q in * by lia.
 destruct (low_word q _ Kw Lw Iw) as (Bd & Reg & V).
 exists (idx (topWord (S q))+1)%N,(3*lowering (S q) w+c)%N,(G-debit (S q) w)%N.
 split;[exact Bd|]. split;[lia|]. split;[|split].
 - unfold lowAim. rewrite <-U. unfold aim. lia.
 - unfold label,fullLabel,lowering. rewrite X. pose proof (LpN_pos (S q)). lia.
 - intros l rr. unfold fullAt,pos. rewrite Reg.
   replace (N.to_nat (3*lowering (S q) w+c)) with (3*N.to_nat (lowering (S q) w)+N.to_nat c)%nat by lia.
   apply Jump.
Qed.
Theorem wrap p h x r :
 digits p h x -> (0<=x -> good p h x) -> (2<=h<r /\ r<=p)%nat -> 15*(x+scale (S r))<8*scale p ->
 forall n t M w G c,
 track p x t n (aim w G) -> M=(r+t)%nat -> (h<n)%nat -> aim w G<scale (S M) ->
 okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 exists t1 n1 a b g,let q:=(r-1+t1)%nat in let T1:=lowAim q a g in
 track p (x+scale (S r)) t1 n1 T1 /\ (h<n1)%nat /\ T1<scale (S (S q)) /\ (2<=a<=LpN (S q))%N /\ (6<=g)%N /\
 seek n (aim w G+scale (S M)) (fullLabel M w c)=seek n1 T1 (label a b) /\
 forall l rr,fullAt w c G n l rr -[tm]->* pos q a b g n1 l rr.
Proof.
 intros D Good R0 Top. pose proof (proj1 D) as Size.
 induction n as [|n IH];intros t M w G c C E H Cap K L I F;[lia|].
 pose proof (proj1 (proj1 C)) as Sum.
 destruct (Z_lt_ge_dec (aim w G) 0) as [Neg|Pos].
 - pose proof (far_enough _ _ _ _ _ _ D (proj1 C) ltac:(lia) Neg) as N0.
   destruct (wrap_now p M w G c (S n) ltac:(lia) K L I F N0) as (a & b & g & A & Hg & V & Lb & Run).
   exists t,(S n),a,b,g. cbv zeta. replace (r-1+t)%nat with (M-1)%nat by lia. replace (S (M-1)) with M by lia.
   rewrite V,Lb. split.
   + pose proof (track_shift _ _ _ _ _ _ C Top) as Z. rewrite <-scale_add in Z.
     replace (t+S r)%nat with (S M) in Z by lia. exact Z.
   + split;[exact H|]. split;[lia|]. split;[exact A|]. split;[exact Hg|]. split;[reflexivity|exact Run].
 - assert (A:0<=aim w G) by lia.
   pose proof (clock_left _ _ _ _ _ _ D (proj1 C) A) as [_ Left].
   assert (Big:(2<=M)%nat) by lia.
   destruct (land_narrow p h x t (S n) M _ D Good (proj1 C) ltac:(lia) (conj A Cap)) as [Z Hit].
   destruct (Land_props _ _ _ Big Hit) as (Ok & Lz & Iz & V).
   pose proof (LpN_ge5 n ltac:(lia)) as L5.
   assert (Y:aim Z (nextG n)=4*aim w G-2*scale (S n)).
   { unfold nextG,aim in *. unfold scale. pose proof (pow4_L n). lia. }
   assert (Run:forall l rr,exists c1,(N.of_nat c1+cellsW Z=c+cellsW w+G+4)%N /\
     fullAt w c G (S n) l rr -[tm]->+ fullAt Z (N.of_nat c1) (nextG n) n l rr).
   { intros l rr. destruct (mark M true w Z G (N.to_nat (6*LpN n)) l (N.to_nat c) (trainR (map N.to_nat (dtsN n)) rr)
        K L Big I F ltac:(lia) Hit) as (c1 & Price & Step).
     exists c1. rewrite N2Nat.id in Price. split;[exact Price|].
     unfold fullAt,nextG. rewrite Nat2N.id. cbn [dtsN]. rewrite lin3e0_fastphi.LpF_eq.
     replace (N.to_nat (6*LpN n)-4)%nat with (N.to_nat (6*LpN n-4)) in Step by lia. exact Step. }
   destruct (Run 0inf 0inf) as (c1 & Price & _).
   assert (Lb:fullLabel (S M) Z (N.of_nat c1)=fullLabel M w c+3*(aim w G+scale (S M))).
   { pose proof (idx3 w (okG_fex w K)) as X1. pose proof (idx3 Z (okG_fex Z Ok)) as X2. rewrite L in X1. rewrite Lz in X2.
     pose proof (pow4_L M) as P1. pose proof (pow4_L (S M)) as P2. fold (scale (S M)) in P1. fold (scale (S (S M))) in P2.
     rewrite scaleS in P2. rewrite LpN_S in *. unfold aim in V |- *. unfold fullLabel. rewrite LpN_S. lia. }
   assert (C1:track p x (S t) n (aim Z (nextG n))) by (rewrite Y;exact (track_next _ _ _ _ _ C)).
   destruct (IH (S t) (S M) Z (nextG n) (N.of_nat c1) C1 ltac:(lia) ltac:(lia)
     ltac:(rewrite Y,(scaleS (S M));pose proof (scale_pos (S n));lia) Ok Lz Iz ltac:(unfold nextG;lia))
     as (t1 & n1 & a & b & g & Tr & Hn & Cp & Ha & Hg & Sk & Path).
   exists t1,n1,a,b,g. cbv zeta in *. split;[exact Tr|]. split;[exact Hn|]. split;[exact Cp|]. split;[exact Ha|]. split;[exact Hg|]. split.
   + rewrite <-Sk. cbn [seek]. rewrite (proj2 (Z.ltb_ge _ 0)) by (pose proof (scale_pos (S M));lia).
     rewrite Y,Lb,(scaleS (S M)). f_equal. ring.
   + intros l rr. destruct (Run l rr) as (c2 & P2 & S2). replace c2 with c1 in S2 by lia.
     exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ S2) (Path l rr)).
Qed.

(* from one dropped marker to the next: size r -> r-1, seed s -> s + 2 4^(r+1) *)
Theorem next_drop p h s r n T v0 :
 (forall c,digits p h (s+c*scale (S r)) /\ (0<=s+c*scale (S r) -> good p h (s+c*scale (S r)))) ->
 (2<=h /\ S h<r<=p)%nat -> halted p h s r n T v0 -> 15*(s+2*scale (S r))<8*scale p ->
 let q:=(r+(p-n))%nat in
 let '(u,Y,v):=seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2) in
 halted p h (s+2*scale (S r)) (r-1) u Y v /\
 forall l rr,freshAt q n T v0 l rr -[tm]->* freshAt (r-1+(p-u)) u Y v (ls l [2%nat;Z.to_nat v0]) rr.
Proof.
 intros Seeds R0 St Top q. unfold halted in St. cbv zeta in St. fold q in St.
 destruct St as (L & Tr & N0 & V6 & Rs & Aim).
 destruct (child_top q ltac:(unfold q;lia)) as (Ok & Len & Id & Ip & _).
 pose proof (scale_pos (S r)) as Sp.
 destruct (Seeds 1) as [D1 G1]. rewrite Z.mul_1_l in D1,G1.
 destruct (Seeds 2) as [D2 G2].
 assert (T1:track p (s+scale (S r)) (p-n) n (aim (childWord q) (Z.to_N (reserve q T)))).
 { rewrite Aim. pose proof (track_shift _ _ _ _ _ (scale (S r)) Tr ltac:(lia)) as Z. rewrite <-scale_add in Z.
   replace (p-n+S r)%nat with (S q) in Z by (unfold q;lia). exact Z. }
 assert (N1:T<0) by (unfold marginSize in N0;lia).
 destruct (wrap p h (s+scale (S r)) r D1 G1 ltac:(lia) ltac:(lia) n (p-n) q (childWord q) (Z.to_N (reserve q T)) 2 T1 eq_refl
   ltac:(lia) ltac:(rewrite Aim;lia) Ok Len Ip ltac:(lia)) as (t1 & n1 & a & b & g & Tr1 & Hn & Cp & Ha & Hg & Sk & Path).
 cbv zeta in *.
 replace (s+scale (S r)+scale (S r)) with (s+2*scale (S r)) in Tr1 by ring.
 pose proof (seek_low p h (s+2*scale (S r)) (r-1) D2 G2 ltac:(lia) n1 t1 _ a b g Tr1 eq_refl Hn Cp (proj2 Ha) Hg (fun _=>proj1 Ha)) as Z.
 cbv zeta in Z. rewrite <-Sk in Z. rewrite Aim in Z.
 replace (fullLabel q (childWord q) 2) with (6*Z.of_N (LpN q)+2) in Z.
 2:{ unfold fullLabel. rewrite Id. pose proof (LpN_ge5 q ltac:(unfold q;lia)). lia. }
 replace (T+scale (S q)+scale (S q)) with (T+2*scale (S q)) in Z by ring.
 destruct (seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as [[u Y] v].
 destruct Z as [Cert Run]. split;[exact Cert|]. intros l rr.
 eapply evstep_trans;[|exact (Run _ rr)].
 unfold freshAt. pose proof (Path (ls l [2%nat;Z.to_nat v0]) rr) as Q. unfold fullAt in Q.
 replace (N.to_nat (Z.to_N (reserve q T))) with (Z.to_nat (reserve q T)) in Q by lia. exact Q.
Qed.
