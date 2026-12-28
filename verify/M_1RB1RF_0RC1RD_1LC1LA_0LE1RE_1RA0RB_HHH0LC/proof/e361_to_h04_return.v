(* 6 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e112_to_e216_room e121_to_e202_path e126_to_e402_gate
 e131_to_f79_base e136_to_e608_balance e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e201_to_e203_parent e210_to_e690_price e21_to_e196_balance
 e37_to_e127_toti e50_to_e87_run e93_to_e191_boundary r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e361_train.
Import lin3e17_any lin3e136_gap lin3e17_val lin3e38_lvk lin3e208_marker lin3e116_abs lin3e213_train lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition headI q g := Ew (W0 q)-Z.of_nat g.
Definition short_space q g :=
 (10<=q)%nat /\ 11<=Z.of_nat g /\ 4*Z.of_nat g<=p4 (S q).
Lemma short_value q g : short_space q g ->
 let I:=headI q g in
 12*Z.of_nat q+6<=I /\ I+11<=p4 (S q) /\
 7*p4 (S q)<=10*shift0 I /\ shift0 I<=p4 (S q).
Proof.
 intros (H & G & U) I. destruct (W0_facts q ltac:(lia)) as (_ & _ & _ & _ & _ & E).
 pose proof (cw0_le q ltac:(lia)).
 pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as T. rewrite <-p4_eq in T. rewrite fourS in U,E |- *.
 unfold shift0,I,headI. destruct (Nat.even (bres (Ew (W0 q)-Z.of_nat g)));lia.
Qed.
Definition tailSize q := (S q+q)%nat.
Definition tailI q g := trv (S q) (shift0 (headI q g)).
Theorem short_train q g : short_space q g ->
 vtrain (K1,[0%nat],q,headI q g) (dtsN (S q)) =
 Some (K1,[0%nat],tailSize q,tailI q g).
Proof.
 intro F. destruct (short_value _ _ F) as (L & U & A & B).
 destruct F as (H & G & T).
 destruct q as [|p];[lia|].
 set (I:=headI (S p) g) in *.
 pose proof (lin3e38_lvk.p4_lin (S (S p)) ltac:(lia)) as K. rewrite <-p4_eq in K.
 apply shifted_train;[exact L|exact U|lia|].
 pose proof (trv_credit (S (S p)) (shift0 I) 2 ltac:(lia) ltac:(lia)). lia.
Qed.
End lin3e361_train.

Module lin3e361_end.
Import lin3e82_word lin3e17_val lin3e38_lvk lin3e51_sweepv lin3e208_marker lin3e116_abs lin3e216_room lin3e213_train lin3e214_end lin3e361_train
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma short_arith I T z :
 1000<=z -> 7*z<=10*I -> I<=z ->
 15*T=15*z*(I+2)-8*z*z-22 ->
 100*z<=T /\ 4*T<=3*(z*z).
Proof.
 intros A L U E.
 pose proof (Z.mul_le_mono_nonneg_l _ _ z ltac:(lia) L) as L1.
 pose proof (Z.mul_le_mono_nonneg_l _ _ z ltac:(lia) U) as U1.
 pose proof (Z.mul_le_mono_nonneg_l _ _ z ltac:(lia) A) as A1.
 ring_simplify in A1. ring_simplify in L1. ring_simplify in U1.
 ring_simplify in E. split;ring_simplify;lia.
Qed.
Lemma exit_room q : (10<=q)%nat ->
 let k:=Z.of_nat (tailSize q) in
 4*(mdZ k+1)+12*k+100<=p4 (S q).
Proof.
 intros H k. pose proof (lin3e214_end.scale_square (S q) ltac:(lia)).
 unfold k,tailSize,mdZ. rewrite Nat2Z.inj_add. rewrite !Nat2Z.inj_succ in *. nia.
Qed.
Definition sizeE q := (3+tailSize q)%nat.
Definition valueE q g := -32*tailI q g-48+128*p4 (tailSize q).
Theorem train_end q g b : short_space q g -> p4 (S q)<=Z.of_N b ->
 vobj (K1,[0%nat],q,headI q g) (OA (dtsN (S q)) b) =
 Some (KE,[],sizeE q,valueE q g-Z.of_N b) /\
 30*p4 (tailSize q)<=valueE q g<=2*p4 (sizeE q).
Proof.
 intros A D. cbn [vobj]. rewrite (short_train _ _ A).
 destruct (short_value _ _ A) as (_ & _ & L & U).
 pose proof (exit_room _ (proj1 A)) as R. cbv zeta in R.
 assert (Q:4*p4 (tailSize q)=p4 (S q)*p4 (S q)).
 { rewrite <-fourS,<-p4plus. f_equal. unfold tailSize. lia. }
 pose proof (lin3e38_lvk.p4_lin (S q) ltac:(destruct A;lia)) as H. rewrite <-p4_eq in H.
 pose proof (compare_p4 (S q) (tailSize q) ltac:(unfold tailSize;lia)).
 assert (P:1000<=p4 (S q)) by (destruct A;lia).
 pose proof (short_arith _ _ _ P L U (trv_formula (S q) (shift0 (headI q g)))) as M.
 fold (tailI q g) in M.
 assert (B:bres (tailI q g)=2%nat) by apply bres_trv.
 unfold valueE,sizeE. split.
 - unfold vend,lval. rewrite B. cbn [hv Nat.even]. change (Z.of_nat 2) with 2. change (Z.of_nat 0) with 0.
   repeat match goal with |- context[(?x <=? ?y)%Z] => rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end.
   reflexivity.
 - rewrite p4plus. change (p4 3) with 64. lia.
Qed.
End lin3e361_end.

Module lin3e361_merge.
Import lin3r_rules lin3t_round lin3k_phi lin3d25_train lin3b1_jump lin3e82_word lin3e107_cfold lin3e136_gap lin3e17_val lin3e190_merge lin3c3_marker
 lin3e38_lvk lin3e82_tok lin3e51_sweepv lin3e116_abs lin3e197_span lin3e216_room lin3e213_train lin3e361_train lin3e361_end lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition trainBill q g := 2+cl K1 [0] (W0 q)+g+(tlenN (dtsN (S q))+15).
Definition near q g l b r :=
 cfgR l 2 (lin3k_phi.enc (phiO q (2*Lp q-2)))
 (tc t1 *> [S0]^^g *> mk6 *> lin3e197_span.behind (S q) b r).
Definition long_space q b := (16*p4 (sizeE q)<=Z.of_nat b)%Z.
Lemma exit_scale q g : short_space q g ->
 let s:=sizeE q in let z:=p4 (S q) in
 (z+12*Z.of_nat s<=valueE q g<=2*p4 s /\ z<=p4 s)%Z.
Proof.
 intro F. intros s z.
 pose proof (four_pos (S q)).
 pose proof (proj2 (train_end q g (Z.to_N z) F ltac:(unfold z;lia))) as V.
 pose proof (compare_p4 (S q) (tailSize q) ltac:(unfold tailSize;lia)).
 pose proof (compare_p4 (tailSize q) s ltac:(unfold s,sizeE;lia)).
 pose proof (lin3e38_lvk.p4_lin (S q) ltac:(destruct F;lia)) as M. rewrite <-p4_eq in M.
 unfold z,s,sizeE,tailSize in *. lia.
Qed.
Theorem merge_paid q g b l r : short_space q g -> (p4 (S q)+12*Z.of_nat (sizeE q)<=Z.of_nat b)%Z ->
 exists X n h, data KE [] (sizeE q) (valueE q g-Z.of_nat b)%Z (trainBill q g+b) X n h /\
 near q g l b r -[tm]->* packet KE [] X l n h r.
Proof.
 intros F D. pose proof (exit_scale q g F) as ((L & U) & A).
 pose proof (four_pos (S q)). set (z:=Z.to_nat (p4 (S q))).
 pose proof (proj1 (train_end _ _ (N.of_nat z) F ltac:(lia))) as T.
 destruct (W0_facts q ltac:(destruct F;lia)) as (_ & L0 & NE & Eq & _).
 assert (P:Rep (K1,[0],q,headI q g) (W0 q) (N.of_nat g)).
 { split;[exact NE|]. split;[exact L0|]. split;[reflexivity|]. unfold Eh,headI. cbn [hv]. lia. }
 destruct (lin3f79_base.vobjXC_ok _ (OA (dtsN (S q)) (N.of_nat z)) _ T _ _ P l 2 ([S0]^^(b-z) *> r))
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
End lin3e361_merge.

Module lin3e361_zero.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3b1_jump lin3m2_ahalf lin3e190_merge lin3e38_lvk lin3e361_train lin3e361_end
 lin3e213_contact lin3e191_boundary lin3e361_merge lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition zerosE q g b :=
 Z.to_nat (Z.of_nat b+lin3e213_contact.base (sizeE q)-valueE q g).
Definition countE q g b :=
 trainBill q g+b-(cellsFN (evenF (sizeE q)) 0 + zerosE q g b).
Definition remainE q g b := zerosE q g b-cOv (sizeE q).
Definition stackE q g b l K r :=
 lin3w_wipe.CHr l K (repeat Tp (S (3+countE q g b)))
  (WOv (sizeE q) *> [S0]^^(remainE q g b) *> r).
Theorem short_zero q g b : short_space q g -> long_space q b ->
 (Z.of_nat (zerosE q g b)=Z.of_nat b+lin3e213_contact.base (sizeE q)-valueE q g /\
  12*p4 (sizeE q)<=Z.of_nat (remainE q g b))%Z /\
 forall l K r, near q g (ls l K) b r -[tm]->+ stackE q g b l K r.
Proof.
 intros F D. pose proof (exit_scale _ _ F) as ((Lo & U) & _).
 pose proof (base_range (sizeE q)) as A.
 pose proof (lin3e38_lvk.p4_lin (sizeE q) ltac:(unfold sizeE,tailSize;destruct F;lia)) as L.
 rewrite <-p4_eq in L. pose proof (proj1 (cOv_spec (sizeE q))) as C.
 assert (S1:10<=sizeE q) by (unfold sizeE,tailSize;destruct F;lia).
 assert (Z:(Z.of_nat (zerosE q g b)=Z.of_nat b+lin3e213_contact.base (sizeE q)-valueE q g)%Z)
   by (unfold zerosE;unfold long_space in D;lia).
 assert (M:cOv (sizeE q)<=zerosE q g b) by (unfold long_space in D;lia).
 split;[split;[exact Z|unfold remainE;unfold long_space in D;lia]|].
 intros l K r. destruct (merge_paid q g b (ls l K) r F ltac:(unfold long_space in D;lia)) as (X & n & h & W & Run).
 assert (Cut:cutoff (evenF (sizeE q)) 0 (zerosE q g b)
   (valueE q g-Z.of_nat b+bias [] (sizeE q) tE)%Z).
 { split;[apply N.le_0_l|]. split;[unfold offset;unfold lin3e213_contact.base in Z;lia|left;reflexivity]. }
 pose proof (converge KE _ _ _ _ _ _ _ (ls l K) r 0 (zerosE q g b) ltac:(discriminate) W Cut) as T.
 eapply evstep_progress_trans;[exact Run|]. eapply evstep_progress_trans;[exact T|].
 pose proof (bc_ovf_x (sizeE q) 0 l K (countE q g b) (remainE q g b) r (Lp_pos _)) as B.
 replace (usedF (FE (sizeE q) tE) 0 0+cOv (sizeE q)+remainE q g b)
  with (zerosE q g b) in B by (unfold usedF,remainE;rewrite Nat.sub_diag;cbn [Nat.add Nat.mul];lia).
 unfold scene. change 0%N with (N.of_nat 0). rewrite phiFN_eq. exact B.
Qed.
End lin3e361_zero.

Module lin3h04_contact.
Import lin3r_rules lin3r_round lin3e82_word lin3c3_marker lin3e208_marker lin3e116_abs lin3e216_room lin3e361_merge lin3e361_end lin3e361_train
 lin3e213_contact lin3e38_lvk lin3e213_train lin3e35_kap lin3e36_res lin3e20_zone lin3e209_supply lin3e203_ret lin3e213_pair lin3e214_end lin3e214_five
 lin3e215_cut lin3e216_gap lin3e203_parent lin3e201_apply lin3e216_five lin3e217_train lin3e126_foldz lin3e218_space lin3e218_limit lin3e218_zero lin3e9_inv
 lin3e218_return lin3e93_sweep lin3e218_pair.
Local Open Scope nat_scope. Local Open Scope Z_scope.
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
 pose proof (Z.mul_le_mono_nonneg_l _ _ w ltac:(lia) LI) as M.
 ring_simplify in M. ring_simplify in TR. ring_simplify. nia.
Qed.
Local Open Scope nat_scope.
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
  16*depth n<=count0 (depth n) (contactV n g b y) (contactB n g b y)) /\ (0<=contactV n g b y)%Z /\
 near q g (ls l (btoks [X])) b (rearPair n y h r) -[tm]->+
 contactOut n g b y l X h r.
Proof.
 intros ka q F (B0 & B1) (Y0 & Y1) A.
 assert (K:3<=ka) by (unfold ka;lia).
 pose proof (PZ ka K) as Pg.
 assert (SM:sizeE q=sizeM ka) by (unfold q,sizeE,tailSize,sizeM,PEof;lia).
 destruct (value_wide q g F) as (Cap & Low).
 set (t:=sizeV (t0 n)). set (left:=ls l (btoks [X])).
 set (d:=contactD q g b). set (B:=trainBill q g+b).
 set (rest:=endpart y (mk6 *> end_train t h r)).
 destruct (merge_paid q g b left (rearPair n y h r) F B0) as (W & n0 & h0 & Dt & Run1).
 assert (Vd:value (sizeE q) d=(valueE q g-Z.of_nat b)%Z) by (unfold value,d,contactD;lia).
 pose proof (compare_p4 (S (countT ka)) (tailSize q)
   ltac:(unfold countT,tsize,q,tailSize,PK;lia)) as CP.
 pose proof (lin3e38_lvk.p4_lin (countT ka) ltac:(unfold countT,tsize;lia)) as Lin.
 rewrite <-p4_eq in Lin. rewrite fourS in CP,B1.
 pose proof (base_range (sizeE q)) as BR.
 assert (SZ:(Z.of_nat (sizeE q)<=2*Z.of_nat (countT ka))%Z)
   by (unfold q,sizeE,tailSize,countT,tsize,PK;lia).
 pose proof (four_pos (countT ka)) as Pc.
 rewrite <-Vd in Dt.
 pose proof (merge_holds _ _ _ _ _ _ left (rearPair n y h r) Dt) as Start.
 destruct (ranges ka K) as (E & _ & _).
 rewrite SM in Start. unfold rearPair in Start. fold ka t in Start.
 rewrite split_train in Start by lia. fold rest in Start.
 assert (Gp:16*sizeM ka+24<=gap (countT ka-1)).
 { pose proof (gapZ (firstT ka)) as GZ. rewrite <-E in GZ. fold (firstT ka). lia. }
 destruct (through_KE [] (sizeM ka) (countT ka) (value (sizeM ka) d) B left rest _
   ltac:(rewrite <-SM,Vd;lia) Gp Start) as (last & R3 & Tail).
 change (tailState (sizeM ka) (countT ka) d B left rest last) in Tail.
 assert (Hi:(3*value (sizeM ka) d<=5*p4 (sizeM ka))%Z) by (rewrite <-SM,Vd;lia).
 destruct (dv_stop _ _ _ _ _ _ _ _ (train_sizes ka K) Hi Y0 Tail) as (Test & R5).
 destruct (scale_room n) as (D & Eh & _). fold ka t in D,Eh.
 pose proof (next_contact _ _ _ _ _ t left h r (train_sizes ka K) Hi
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
 - split;[destruct Tl as (_ & U2 & _);unfold contactV,contactE;cbv zeta in U2 |- *;unfold d,t,q,ka in U2 |- *;lia|].
   unfold contactOut.
   eapply evstep_progress_trans;[exact Run1|].
   eapply evstep_progress_trans;[exact R3|].
   eapply evstep_progress_trans;[exact R5|].
   eapply evstep_progress_trans;[exact R6|].
   eapply evstep_progress_trans;[exact R7|]. exact R8.
Qed.
End lin3h04_contact.

Module lin3h04_return.
Import lin3e216_room lin3e361_end lin3e213_contact lin3e213_train lin3e35_kap lin3e36_res lin3e20_zone lin3e209_supply lin3e213_pair lin3e214_end
 lin3e216_five lin3e361_train lin3h04_contact lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma contact_floor ka g b :
 let q:=PK ka in (3<=ka)%nat -> short_space q g ->
 0<=Z.of_nat b<=3*p4 (S (countT ka)) ->
 value (sizeM ka) (contactD q g b)=valueE q g-Z.of_nat b /\
 p4 (lin3e216_five.height ka)<=3*trainOut (sizeM ka) (countT ka) (contactD q g b).
Proof.
 intros q K F (B0 & B1).
 pose proof (PZ ka K) as Pg. pose proof (lZ ka K) as Lg.
 assert (SM:sizeE q=sizeM ka) by (unfold q,sizeE,tailSize,sizeM,PEof;lia).
 assert (Vd:value (sizeM ka) (contactD q g b)=valueE q g-Z.of_nat b)
   by (unfold value,contactD;rewrite SM;lia).
 split;[exact Vd|].
 destruct (value_wide q g F) as (_ & Low).
 pose proof (compare_p4 (S (countT ka)) (tailSize q)
   ltac:(unfold countT,tsize,q,tailSize,PK;lia)) as CP.
 unfold trainOut. rewrite Vd.
 pose proof (trv_formula (countT ka) (valueE q g-Z.of_nat b)) as TR.
 unfold lin3e216_five.height. rewrite <-SM. unfold sizeE.
 replace (countT ka+(3+tailSize q))%nat with (3+(countT ka+tailSize q))%nat by lia.
 rewrite !lin3e214_end.p4plus. change (p4 3) with 64.
 rewrite fourS in CP,B1.
 pose proof (four_pos (countT ka)) as Pc.
 set (P1:=p4 (countT ka)) in *. set (T:=p4 (tailSize q)) in *.
 set (val:=valueE q g-Z.of_nat b) in *.
 assert (LV:27*T<=val) by (unfold val;lia).
 pose proof (Z.mul_le_mono_nonneg_l _ _ P1 ltac:(lia) LV) as M1.
 assert (LP:4*P1<=T) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ P1 ltac:(lia) LP) as M2.
 nia.
Qed.
Local Open Scope nat_scope.
End lin3h04_return.
