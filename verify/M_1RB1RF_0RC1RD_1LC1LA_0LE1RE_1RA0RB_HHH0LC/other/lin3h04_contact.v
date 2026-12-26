From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi lin3e194_cut.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3d25_train lin3b1_jump lin3e82_word lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e17_val lin3e190_merge lin3c3_marker lin3e51_sweepv lin3e208_marker lin3e116_abs lin3e197_span lin3e216_room lin3e361_merge lin3e361_end lin3e361_train lin3e136_gap lin3e213_contact lin3e38_lvk lin3e82_tok lin3e213_train lin3e35_kap lin3e36_res lin3e20_zone lin3e209_supply lin3e203_ret lin3e213_pair lin3e214_end lin3e214_five lin3e215_cut lin3e216_gap lin3e203_parent lin3e201_apply lin3e216_five lin3e217_train lin3e126_foldz lin3e218_space lin3e218_limit lin3e218_zero lin3e9_inv lin3e218_return lin3e93_sweep lin3e218_pair.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem merge_short q g b l r : short_space q g ->
 (p4 (S q)+12*Z.of_nat (sizeE q)<=Z.of_nat b)%Z ->
 exists X n h, data KE [] (sizeE q) (valueE q g-Z.of_nat b)%Z (trainBill q g+b) X n h /\
 near q g l b r -[tm]->* packet KE [] X l n h r.
Proof.
 intros F D. pose proof (exit_scale q g F) as ((L & U) & A).
 pose proof (four_pos (S q)). set (z:=Z.to_nat (p4 (S q))).
 assert (Zb:Z.of_nat z=p4 (S q)) by (unfold z;lia).
 assert (G:z+12*sizeE q<=b) by lia.
 pose proof (proj1 (train_end _ _ (N.of_nat z) F ltac:(lia))) as T.
 destruct (W0_facts q ltac:(destruct F;lia)) as (_ & L0 & NE & Eq & _).
 assert (P:Rep (K1,[0],q,headI q g) (W0 q) (N.of_nat g)).
 { split;[exact NE|]. split;[exact L0|]. split;[reflexivity|]. unfold Eh,headI. cbn [hv]. lia. }
 destruct (vobjXC_ok _ (OA (dtsN (S q)) (N.of_nat z)) _ T _ _ P l 2 ([S0]^^(b-z) *> r))
  as (X & N & n & (NX & LX & HX & V) & Run & Cost).
 cbn [clS olen1] in Cost. rewrite !Nat2N.id in Cost.
 exists X,n,(N.to_nat N+(b-z)). split.
 - unfold Eh in V. change (hv []) with 0%Z in V.
   split;[exact NX|]. split;[exact HX|]. split;[exact LX|].
   split;[split;rewrite LX;lia|]. split;[lia|unfold full,trainBill;lia].
 - unfold near,lin3e197_span.behind. rewrite Eq. replace (S q-1) with q by lia.
   rewrite dts_train by (destruct F;lia).
   cbn [objsV] in Run. rewrite !Nat2N.id,dtsN_S in Run.
   cbn [List.map trainR] in Run. rewrite lin3e0_fastphi.LpF_eq,LpN_eq in Run.
   replace (N.to_nat (6*N.of_nat (Lp q))) with (6*Lp q) in Run by lia.
   replace b with (z+(b-z)) at 1 by lia. unfold packet. rewrite !zsplit. exact Run.
Qed.
Local Open Scope Z_scope.
Lemma upper_wide q p d : (10<=p /\ p<=q<=2*p)%nat ->
 3*value q d <= 5*p4 q ->
 3*(trainOut q p d+2) <= 5*p4 (p+q).
Proof.
 intros (A & B) H. unfold trainOut.
 pose proof (trv_formula p (value q d)).
 pose proof (scale_square _ A).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) H).
 rewrite p4plus. nia.
Qed.
Lemma value_wide q g : short_space q g ->
 3*valueE q g<=5*p4 (sizeE q) /\ 30*p4 (tailSize q)<=valueE q g.
Proof.
 intros F. pose proof F as (H & G & U).
 split;[|exact (proj1 (proj2 (train_end q g (Z.to_N (p4 (S q))) F
    ltac:(pose proof (four_pos (S q));lia))))].
 destruct (short_value q g F) as (_ & _ & LI & _).
 pose proof (trv_formula (S q) (shift0 (headI q g))) as TR.
 unfold valueE,tailI in *. unfold sizeE,tailSize.
 replace (3+(S q+q))%nat with (3+(q+S q))%nat by lia.
 replace (S q+q)%nat with (q+S q)%nat by lia.
 rewrite !lin3e214_end.p4plus. change (p4 3) with 64.
 pose proof (four_pos q) as Pw.
 rewrite fourS in *. set (w:=p4 q) in *.
 set (I:=shift0 (headI q g)) in *.
 pose proof (Z.mul_le_mono_nonneg_l _ _ w ltac:(lia) LI) as M.
 set (T0:=trv (S q) I) in *.
 ring_simplify in M. ring_simplify in TR. ring_simplify. nia.
Qed.
Local Open Scope nat_scope.
Lemma choose_wide p q V y :
 10<=p /\ p<=q<=2*p -> bres V=2 ->
 (2<=V)%Z -> (3*(V+2)<=5*p4 (p+q))%Z -> (p4 p<=Z.of_nat y)%Z ->
 let z:=p+q in let k:=pay z in
 k+12*S z<=y /\ (12*Z.of_nat (S z)<=nextV z V k)%Z /\
 vendV (KE,[],z,V) (N.of_nat k) =
 Some (KE,[0],S z,nextV z V k).
Proof.
 intros A R H U Y z k.
 destruct (price _ _ A) as (P & T). pose proof (enough _ _ A) as D.
 fold z in P,T,D,U.
 assert (X:(0<=toll z)%Z) by (unfold toll,mdeZ;nia).
 assert (E:Z.of_nat k=toll z) by (unfold k,pay;lia).
 split;[lia|]. split;[unfold nextV,dvValue;lia|].
 unfold vendV,lval. rewrite R,nat_N_Z. change (hv []) with 0%Z.
 unfold toll in P,D,E. unfold nextV,dvValue. assert (1<=z) by (unfold z;lia).
 repeat match goal with |- context[(?a <=? ?b)%Z] =>
   rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end.
 reflexivity.
Qed.
Theorem dv_stop_wide q p d B l y r last :
 10<=p /\ p<=q<=2*p ->
 (3*value q d <= 5*p4 q)%Z -> (p4 p<=Z.of_nat y)%Z ->
 tailState q p d B l (endpart y r) last ->
 testO q p d B y /\ last -[tm]->* stopO q p d B l y r.
Proof.
 intros A H G (R & U & X & n & L & E & M & ->).
 set (z:=p+q) in *. set (V:=trainOut q p d) in *.
 set (k:=pay z). set (b:=y-k).
 pose proof (upper_wide q p d A H) as T.
 destruct (choose_wide _ _ _ _ A R ltac:(pose proof (four_pos 0);lia) T G) as (Y & P & D).
 fold z k in Y,P,D. assert (Y0:k+b=y) by (unfold b;lia).
 assert (RX:Rep (KE,[],z,V) X 2).
 { split;[intro F;rewrite F in L;cbn in L;unfold z in *;lia|]. split;[exact L|].
   split;[reflexivity|]. unfold Eh. change (hv []) with 0%Z. lia. }
 destruct (vendVC_ok _ _ _ D _ _ RX l n ([S0]^^b *> r)) as (W & J & m & F & X1 & C).
 rewrite Nat2N.id in X1,C. cbn [clS] in C.
 destruct F as (NE & LW & HH & EW).
 unfold Eh in EW. change (hv [0]) with 0%Z in EW.
 assert (W1:data KE [0] (S z) (nextV z V y) (massO p B y) W m (N.to_nat J+b)).
 { split;[exact NE|]. split;[exact HH|]. split;[exact LW|].
   split;[split;rewrite LW;unfold b;lia|]. split.
   - unfold nextV in *. lia.
   - unfold full,massO. lia. }
 destruct (discard KE [0] (S z) (nextV z V y) (massO p B y) W m (N.to_nat J+b) l r
    ltac:(discriminate) W1) as (s & t & h & K & J1 & O & M1 & X2).
 destruct (to_boundary _ _ _ _ _ _ l r K J1 O M1) as (Z0 & X3).
 split;[exact Z0|]. unfold packet in X2. rewrite zsplit in X2.
 unfold endpart. rewrite <-Y0 at 1. rewrite zsplit.
 eapply evstep_trans;[exact X1|]. exact (evstep_trans _ _ _ _ X2 X3).
Qed.
Lemma next_reserve_wide q p d y t :
 10<=p /\ p<=q<=2*p -> (3*value q d<=5*p4 q)%Z ->
 t+4<=p+q -> (Z.of_nat y<=p4 (p+q))%Z ->
 let z:=p+q in
 (p4 t+16*Z.of_nat (S z)+24 <=nextV z (trainOut q p d) y)%Z.
Proof.
 intros A H L Y z. pose proof (upper_wide _ _ _ A H) as T.
 pose proof (compare_p4 (t+4) z ltac:(unfold z;lia)) as C4.
 rewrite lin3e214_end.p4plus in C4. change (p4 4) with 256%Z in C4.
 pose proof (four_pos t).
 pose proof (lin3e38_lvk.p4_lin z ltac:(unfold z;lia)) as M.
 rewrite <-p4_eq in M. unfold nextV,dvValue. fold z in T,Y. lia.
Qed.
Theorem next_contact_wide q p d B y t l h r :
 10<=p /\ p<=q<=2*p -> (3*value q d<=5*p4 q)%Z ->
 1<=t -> t+4<=p+q -> (Z.of_nat y<=p4 (p+q))%Z ->
 testO q p d B y ->
 PairInvO (S (p+q)) t (newDebt q p d y) (massO p B y) l (endpart h r)
   (stopO q p d B l y (mk6 *> end_train t h r)).
Proof.
 intros A H T L G R.
 pose proof (next_reserve_wide _ _ _ _ _ A H L G) as X.
 pose proof (four_pos t).
 pose proof (high_index (p+q) (trainOut q p d) y (massO p B y) R ltac:(lia)) as J.
 unfold PairInvO,oddValue. cbv zeta.
 assert (E:oddU (S (p+q)) (newDebt q p d y)=posO (p+q) (trainOut q p d) y)
  by (unfold oddU,newDebt,lin3e194_cut.deficit,familyO;ring).
 rewrite E. split;[exact R|]. split;[exact J|]. split.
 - unfold newDebt. unfold testO,Result in R. cbv zeta in R.
   destruct R as (_ & _ & _ & [Z|Z]);lia.
 - split;[unfold posO;lia|]. unfold stopO. rewrite split_train by exact T. reflexivity.
Qed.
Definition rearPair n y h r :=
 let ka:=S (S n)+2 in
 mk6 *> end_train (countT ka) y (mk6 *> end_train (sizeV (t0 n)) h r).
Definition contactD q g b := (valueE q g-Z.of_nat b-lin3e213_contact.base (sizeE q))%Z.
Definition contactE n g b y :=
 let ka:=S (S n)+2 in newDebt (sizeM ka) (countT ka) (contactD (PK ka) g b) y.
Definition contactV n g b y :=
 let ka:=S (S n)+2 in
 trv (sizeV (t0 n)) (oddValue (S (height ka)) (contactE n g b y)).
Definition contactB n g b y :=
 let ka:=S (S n)+2 in
 massO (countT ka) (trainBill (PK ka) g+b) y+trainMass (sizeV (t0 n)).
Definition contactOut n g b y l X h r :=
 returned0 (depth n) (contactV n g b y) (contactB n g b y) l X h r.
Theorem short_contact n g b y h l X r :
 let ka:=S (S n)+2 in let q:=PK ka in
 short_space q g ->
 (p4 (S q)+12*Z.of_nat (sizeE q)<=Z.of_nat b<=3*p4 (S (countT ka)))%Z ->
 (p4 (countT ka)<=Z.of_nat y<=p4 (height ka))%Z -> slack (depth n) h ->
 ((196*p4 (depth n)<=Z.of_nat (residue0 (depth n) (contactV n g b y) h))%Z /\
  16*depth n<=count0 (depth n) (contactV n g b y) (contactB n g b y)) /\
 near q g (ls l (btoks [X])) b (rearPair n y h r) -[tm]->+
 contactOut n g b y l X h r.
Proof.
 intros ka q F (B0 & B1) (Y0 & Y1) A.
 assert (K:3<=ka) by (unfold ka;lia).
 pose proof (PZ ka K) as Pg. pose proof (lZ ka K) as Lg.
 assert (SM:sizeE q=sizeM ka) by (unfold q,sizeE,tailSize,sizeM,PEof;lia).
 destruct (value_wide q g F) as (Cap & Low).
 set (t:=sizeV (t0 n)). set (left:=ls l (btoks [X])).
 set (d:=contactD q g b). set (B:=trainBill q g+b).
 set (rest:=endpart y (mk6 *> end_train t h r)).
 destruct (merge_short q g b left (rearPair n y h r) F B0) as (W & n0 & h0 & Dt & Run1).
 assert (Vd:value (sizeE q) d=(valueE q g-Z.of_nat b)%Z) by (unfold value,d,contactD;lia).
 pose proof (compare_p4 (S (countT ka)) (tailSize q)
   ltac:(unfold countT,tsize,q,tailSize,PK;lia)) as CP.
 pose proof (lin3e38_lvk.p4_lin (countT ka) ltac:(unfold countT,tsize;lia)) as Lin.
 rewrite <-p4_eq in Lin. rewrite fourS in CP,B1.
 pose proof (base_range (sizeE q)) as BR.
 assert (SZ:(Z.of_nat (sizeE q)<=2*Z.of_nat (countT ka))%Z)
   by (unfold q,sizeE,tailSize,countT,tsize,PK;lia).
 pose proof (four_pos (countT ka)) as Pc.
 assert (Dpos:(0<d)%Z) by (unfold d,contactD;lia).
 rewrite <-Vd in Dt.
 destruct (canonical _ _ _ _ _ _ left (rearPair n y h r) Dpos Dt) as (Rdy & Run2).
 destruct (ranges ka K) as (E & _ & _).
 assert (P0:PairInv (sizeM ka) (countT ka) d B left rest
    (point (sizeM ka) d B left (rearPair n y h r))).
 { split;[split;[unfold sizeM,PEof;lia|rewrite <-SM,Vd;lia]|].
   split;[rewrite <-SM;exact Rdy|].
   unfold rearPair. fold ka t. rewrite split_train by lia. reflexivity. }
 pose proof P0 as P1. rewrite E in P1.
 assert (Gp:28*sizeM ka+36<=gap (firstT ka)).
 { pose proof (gapZ (firstT ka)) as GZ. rewrite <-E in GZ. lia. }
 destruct (across_train _ _ _ _ _ _ _ P1 Gp) as (mid & last & R3 & _ & R4 & Tail).
 rewrite <-E in Tail.
 assert (Hi:(3*value (sizeM ka) d<=5*p4 (sizeM ka))%Z) by (rewrite <-SM,Vd;lia).
 destruct (dv_stop_wide _ _ _ _ _ _ _ _ (train_sizes ka K) Hi Y0 Tail) as (Test & R5).
 destruct (scale_room n) as (D & Eh & _). fold ka t in D,Eh.
 pose proof (next_contact_wide _ _ _ _ _ t left h r (train_sizes ka K) Hi
   ltac:(lia) Eh Y1 Test) as PO.
 destruct (older_sizes n) as (Q & _). fold ka t in Q.
 pose proof (four_pos 0) as Pos.
 assert (U:(0<=trainOut (sizeM ka) (countT ka) d)%Z)
   by (destruct Tail as (_ & U & _);lia).
 pose proof (second_credit (sizeM ka) (countT ka) d y t D
    ltac:(unfold height in Q;lia) U) as Cr.
 destruct (second_train n _ _ _ _ _ PO) as (out & R6 & Tl).
 destruct (clear_dv (S (height ka)) t (newDebt (sizeM ka) (countT ka) d y) _ _ _ _ _
    ltac:(lia) Cr A Tl) as (Gf & R7).
 destruct (from_zero (depth n) (contactV n g b y) (contactB n g b y) l X h r Gf) as (Bd & R8).
 split.
 - split;[exact Bd|]. apply counter_lower. exact Cr.
 - unfold contactOut.
   eapply evstep_progress_trans;[exact Run1|].
   eapply evstep_progress_trans;[exact Run2|].
   rewrite SM.
   eapply evstep_progress_trans;[exact R3|].
   eapply evstep_progress_trans;[exact R4|].
   eapply evstep_progress_trans;[exact R5|].
   eapply evstep_progress_trans;[exact R6|].
   eapply evstep_progress_trans;[exact R7|]. exact R8.
Qed.
