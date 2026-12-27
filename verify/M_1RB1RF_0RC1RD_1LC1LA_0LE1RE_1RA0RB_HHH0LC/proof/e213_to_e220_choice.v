(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c3_to_d28_climb d31_to_e16_pi e106_to_e194_cut e115_to_e362_gate e126_to_e402_gate
 e17_to_f74_low e197_to_e213_contact e26_to_e485_digits e27_to_e28_merge e27_to_xv8_fall e30_to_e40_chk e35_to_e36_word e35_to_e702_cancel
 e39_to_e365_tight e82_to_e90_run e83_to_e89_tokj e89_to_e701_range e93_to_e612_life m1_to_m2_reent.
From L3 Require lin3e213_train.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e213_pair.
Import lin3e51_wake lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3r13_psi lin3d25_train lin3c3_marker lin3e93_sweep lin3r19_jump lin3e190_merge
 lin3e191_boundary lin3e194_cut lin3e212_edge lin3e126_dv lin3e213_contact lin3e38_lvk lin3e213_train lin3e35_kap lin3e36_res lin3e20_zone
 lin3e115_entry lin3e209_supply lin3e212_merge lin3e212_short lin3e203_ret.
Local Open Scope nat_scope.
Lemma scale_guard q p d :
 5<=S p -> S p+3<=q<=2*S p ->
 (p4 q-3*p4 (S (S p))<d)%Z ->
 reserve q (S p) d /\ 28*q+36<=gap p.
Proof.
 intros P Q D. pose proof (base_range q).
 pose proof (p4_lin _ P) as A. rewrite <-p4_eq in A.
 pose proof (gapZ p).
 assert (Y:(p4 (S (S (S (S p))))<=p4 q)%Z).
 { rewrite !p4_eq. apply Z.pow_le_mono_r;lia. }
 rewrite (fourS (S (S (S p)))),(fourS (S (S p))),(fourS (S p)) in Y.
 rewrite (fourS (S p)) in D. unfold reserve,value. lia.
Qed.
Definition sizeM ka := PEof (PK ka).
Definition countT ka := tsize (P0K ka).
Definition firstT ka := countT ka-1.
Definition total ka a v rho n :=
 mass (family ka) rho (N.to_nat n) (N.to_nat (avail ka a v)).
Lemma ranges ka : 3<=ka ->
 countT ka=S (firstT ka) /\ 5<=countT ka /\
 countT ka+3<=sizeM ka<=2*countT ka.
Proof.
 intro K. pose proof (PZ ka K). pose proof (lZ ka K).
 unfold firstT,countT,tsize,sizeM,PEof,PK. lia.
Qed.
Lemma fits ka a v rho n : 3<=ka -> shortfall ka a v rho n ->
 reserve (sizeM ka) (countT ka) (margin ka a v) /\ 28*sizeM ka+36<=gap (firstT ka).
Proof.
 intros K (_ & E & _ & G & L & _).
 destruct (ranges ka K) as (C & P & Q).
 rewrite C in P,Q |- *. apply scale_guard;[exact P|exact Q|].
 unfold margin. rewrite <-C. unfold countT,sizeM. rewrite <-p4_eq in L. lia.
Qed.
Lemma at_start ka a v rho n : shortfall ka a v rho n ->
 ready (sizeM ka) (margin ka a v) (total ka a v rho n).
Proof.
 intro H. pose proof (proj1 (contact_law _ _ _ _ _ H)) as A.
 destruct A as (U & J & T & R & E).
 split;[exact (conj J (conj R E))|]. split;[exact T|].
 destruct H as (L & D & _ & _ & _ & _).
 set (F:=family ka). set (j:=indexAt ka a v). set (h:=leftAt ka a v).
 assert (S1:(rho<=maxSN F)%N) by (change (rho<=LpN (PEof (PK ka))-1)%N;lia).
 pose proof (used_psi F rho rho (or_introl eq_refl) S1 (N.le_refl _)) as X.
 rewrite N.sub_diag in X.
 unfold demand in D. change (Z.of_N (usedFN F rho rho)) with (Z.of_N (usedFN (FE (PEof (PK ka)) tE) rho rho)) in X.
 assert (Y:offset F rho (N.to_nat (avail ka a v))=target ka a v).
 { unfold offset,target,margin,F in *. lia. }
 assert (J0:(target ka a v<=psi F (maxSN F))%Z).
 { pose proof (lin3e194_cut.increasing F rho _ (or_introl eq_refl) (N.le_refl _) S1).
   unfold offset in Y. lia. }
 pose proof (proj1 (exact_stop F _ (or_introl eq_refl) J0)) as C.
 change (cutoff F j h (target ka a v)) in C.
 pose proof (cutoff_le F _ _ _ rho (or_introl eq_refl) C ltac:(unfold offset in Y;lia)).
 destruct C as (_ & V & _).
 change (mass F j (total ka a v rho n-(cellsFN F j+h)) h=total ka a v rho n).
 unfold total,mass. fold F. unfold offset,psi in V,Y. lia.
Qed.
Import lin3e83_law lin3e9_inv.
Definition waiting ka a l := ls l (btoks [Z.to_N (tok1 ka (i6K ka a))]).
Definition endpart y r := Dv *> [S0]^^y *> r.
Definition hit ka a v rho n l y r :=
 contact ka a v l (mk6 *> end_train (countT ka) y r) rho n.
Definition mergeTrace ka a v rho n l y r mid last :=
 let q:=sizeM ka in let p:=firstT ka in let d:=margin ka a v in
 let B:=total ka a v rho n in let left:=waiting ka a l in let rest:=endpart y r in
 let c:=hit ka a v rho n l y r in
 PairInv q (countT ka) d B left rest c /\ c -[tm]->* mid /\
 PairInv (S q) p (advance q p d) (carry B (gap p)) left rest mid /\
 mid -[tm]->* last /\ tailState q (countT ka) d B left rest last.
Lemma split_train t y r : 1<=t ->
 mk6 *> end_train t y r = trainR (dts t) (endpart y r).
Proof.
 destruct t as [|t];[lia|]. intros _. unfold end_train. replace (S t-1) with t by lia. reflexivity.
Qed.
Theorem merge_contact ka a v rho n l y r :
 3<=ka -> shortfall ka a v rho n ->
 exists mid last, mergeTrace ka a v rho n l y r mid last.
Proof.
 intros K H. destruct (fits _ _ _ _ _ K H) as (F & G).
 destruct (ranges _ K) as (E & U & _).
 assert (A:PairInv (sizeM ka) (countT ka) (margin ka a v)
     (total ka a v rho n) (waiting ka a l) (endpart y r) (hit ka a v rho n l y r)).
 { split;[exact F|]. split;[exact (at_start _ _ _ _ _ H)|].
   unfold hit. rewrite split_train by lia.
   unfold contact,point,counter,atJ,atH,threshold,indexAt,leftAt,target,
      total,waiting,evenF,family,sizeM. reflexivity. }
 pose proof A as A0. rewrite E in A.
 destruct (across_train _ _ _ _ _ _ _ A G) as (m & z & P & M & R & Y).
 exists m,z. split;[exact A0|]. split;[exact P|]. split;[exact M|]. split;[exact R|].
 rewrite <-E in Y. exact Y.
Qed.
End lin3e213_pair.

Module lin3e214_end.
Import lin3r_rules lin3e82_word lin3e107_cfold lin3e212_edge lin3e213_contact lin3e213_train lin3e35_kap lin3e36_res lin3e115_entry lin3e212_merge
 lin3e212_short lin3e213_pair lin3e214_ceiling lin3e104_cst lin3e92_inv lin3e94_reg lin3e126_foldz lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma high ka a v : (3<=ka)%nat -> EntryOKb ka a=true ->
 2*value (sizeM ka) (margin ka a v) < 3*p4 (sizeM ka).
Proof.
 intros K G. destruct (tests _ _ K G) as (_ & _ & _ & B & _).
 set (P:=PK ka) in *. set (r:=remT ka (i6K ka a) 2).
 assert (R:4*r<=4^Z.of_nat P).
 { unfold r,remT. fold P. unfold bandT in B. fold P in B. lia. }
 pose proof (PZ ka K). pose proof (lZ ka K).
 pose proof (ceiling P (szPL ka 0 K) r ltac:(unfold P,PK;lia) R) as L.
 pose proof (base_range (sizeM ka)).
 unfold value,margin,debit. fold P r.
 unfold sizeM in *. unfold P in *. rewrite p4_eq. lia.
Qed.
Lemma scale_square p : (10<=p)%nat ->
 1000*(Z.of_nat p+1)*(Z.of_nat p+1)<=p4 p.
Proof.
 induction p as [|p IH];intro P;[lia|].
 destruct (Nat.eq_dec 10 (S p)) as [E|E].
 - rewrite <-E. vm_compute. discriminate.
 - rewrite fourS,Nat2Z.inj_succ. specialize (IH ltac:(lia)). nia.
Qed.
Lemma p4plus p q : p4 (p+q)=p4 p*p4 q.
Proof. rewrite !p4_eq, Nat2Z.inj_add,Z.pow_add_r by lia. reflexivity. Qed.
Definition toll z := 4*(mdeZ (Z.of_nat z)+1)+32*Z.of_nat z+40.
Definition dvValue z V := -8*V-16+16*p4 z.
Lemma price p q : (10<=p /\ p<=q<=3*p)%nat ->
 toll (p+q)+16<=p4 p /\ p4 p<=p4 (p+q).
Proof.
 intros (A & B). split.
 - pose proof (scale_square _ A). unfold toll,mdeZ. rewrite Nat2Z.inj_add. nia.
 - rewrite !p4_eq. apply Z.pow_le_mono_r;lia.
Qed.
Lemma upper q p d : (10<=p /\ p<=q<=3*p)%nat ->
 2*value q d < 3*p4 q ->
 2*(trainOut q p d+2) <= 3*p4 (p+q).
Proof.
 intros (A & B) H. unfold trainOut.
 pose proof (trv_formula p (value q d)).
 pose proof (scale_square _ A).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) (Z.lt_le_incl _ _ H)).
 rewrite p4plus. nia.
Qed.
Definition nextV z V y := dvValue z V-Z.of_nat y.
Lemma dvSelect p q V y :
 (10<=p /\ p<=q<=3*p)%nat -> bres V=2%nat ->
 2<=V -> 2*(V+2)<=3*p4 (p+q) -> p4 p<=Z.of_nat y ->
 vendV (KE,[],(p+q)%nat,V) (N.of_nat y) =
 Some (KE,[0%nat],S (p+q),nextV (p+q) V y).
Proof.
 intros A R H U Y. destruct (price _ _ A) as (P & T).
 unfold vendV,lval. rewrite R,nat_N_Z. change (hv []) with 0.
 unfold toll in P. unfold nextV,dvValue.
 repeat match goal with |- context[(?a <=? ?b)%Z] =>
   rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end.
 reflexivity.
Qed.
Local Open Scope nat_scope.
Definition passed q p d B l y r c :=
 let z:=p+q in let V:=trainOut q p d in
 let s:=(KE,[0],S z,nextV z V y) in
 exists W G n, Rep s W G /\
 n+cl KE [0] W+N.to_nat G=B+trainMass p+(10+y) /\
 c=cfgK KE [0] W l n ([S0]^^(N.to_nat G) *> r).
Theorem cross_dv q p d B l y r last :
 10<=p /\ p<=q<=3*p ->
 (2*value q d < 3*p4 q)%Z -> (p4 p<=Z.of_nat y)%Z ->
 tailState q p d B l (endpart y r) last ->
 exists c, last -[tm]->* c /\ passed q p d B l y r c.
Proof.
 intros A H G (R & U & X & n & L & E & M & ->).
 pose proof (upper q p d A H) as T.
 pose proof (dvSelect p q _ _ A R ltac:(pose proof (four_pos 0);lia) T G) as D.
 assert (RX:Rep (KE,[],p+q,trainOut q p d) X 2).
 { split;[intro F;rewrite F in L;cbn in L;lia|]. split;[exact L|].
   split;[reflexivity|]. unfold Eh. change (hv []) with 0%Z. lia. }
 destruct (vendVC_ok _ _ _ D _ _ RX l n r) as (W & J & m & F & P & C).
 rewrite Nat2N.id in P,C. cbn [clS] in C.
 eexists. split;[exact P|]. exists W,J,m. split;[exact F|]. split;[lia|reflexivity].
Qed.
End lin3e214_end.

Module lin3e215_cut.
Import lin3r_rules lin3t_round lin3b1_jump lin3r13_psi lin3e82_word lin3e107_cfold lin3e190_merge lin3e191_boundary lin3e194_cut lin3e212_edge
 lin3e213_contact lin3e213_pair lin3e126_foldz lin3e214_end lin3e82_tok lin3e93_sweep lin3e213_train.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition boundary F U B l r :=
 let j:=stopAt F U in let h:=remGap F U in
 scene F j l (B-(cellsFN F j+h)) h r.
Definition Result F U B :=
 let j:=stopAt F U in let h:=remGap F U in
 let d:=deficit F U in
 cutoff F j h U /\
 mass F j (B-(cellsFN F j+h)) h=B /\
 (Z.of_N (usedFN F j j)-Z.of_nat h=d)%Z /\
 ((d<=0)%Z /\ j=0%N /\ Z.of_nat h=(-d)%Z \/
  (0<d)%Z /\ (1<=j)%N /\ h<=3 /\ (N.of_nat h<usedFN F j 1)%N).
Theorem to_boundary F U B s n g l r :
 famOK F -> (s<=maxSN F)%N -> offset F s g=U -> mass F s n g=B ->
 Result F U B /\ scene F s l n g r -[tm]->* boundary F U B l r.
Proof.
 intros K S1 E M.
 assert (T:(U<=psi F (maxSN F))%Z).
 { pose proof (lin3e194_cut.increasing F s _ K (N.le_refl _) S1).
   unfold offset in E. lia. }
 destruct (exact_stop _ _ K T) as (C & D & H).
 split;[|exact (land _ _ _ _ _ _ _ l r B K C S1 E M)].
 unfold Result. cbv zeta. split;[exact C|].
 pose proof (cutoff_le F U _ _ s K C ltac:(unfold offset in E;lia)).
 destruct C as (A & O & J).
 split.
 - unfold mass in M |- *. unfold offset,psi in O,E. lia.
 - split;[exact D|]. unfold offset in O. unfold deficit.
   destruct H as [Z0|[I Y]].
   + rewrite Z0 in O |- *. left. lia.
   + right. pose proof (single_limit F _ K (conj I A)).
     destruct J as [J|J];[lia|].
     pose proof (lin3e194_cut.increasing F 0 (stopAt F U-1) K ltac:(lia) ltac:(lia)). lia.
Qed.
Definition familyO z := FO (S z) tE.
Definition posO z V y := (nextV z V y+bias [0%nat] (S z) tE)%Z.
Definition massO p B y := B+trainMass p+(10+y).
Lemma enough p q : 10<=p /\ p<=q<=3*p ->
 (toll (p+q)+Z.of_nat (12*S (p+q)) <=p4 p)%Z.
Proof.
 intros (A & B). pose proof (scale_square _ A).
 unfold toll,mdeZ. rewrite Nat2Z.inj_mul,!Nat2Z.inj_succ,!Nat2Z.inj_add.
 change (Z.of_nat 12) with 12%Z. nia.
Qed.
Definition pay z := Z.to_nat (toll z).
Lemma choose p q V y :
 10<=p /\ p<=q<=3*p -> bres V=2 ->
 (2<=V)%Z -> (2*(V+2)<=3*p4 (p+q))%Z -> (p4 p<=Z.of_nat y)%Z ->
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
Definition stopO q p d B l y r :=
 boundary (familyO (p+q)) (posO (p+q) (trainOut q p d) y) (massO p B y) l r.
Definition testO q p d B y :=
 Result (familyO (p+q)) (posO (p+q) (trainOut q p d) y) (massO p B y).
Theorem dv_stop q p d B l y r last :
 10<=p /\ p<=q<=3*p ->
 (2*value q d < 3*p4 q)%Z -> (p4 p<=Z.of_nat y)%Z ->
 tailState q p d B l (endpart y r) last ->
 testO q p d B y /\ last -[tm]->* stopO q p d B l y r.
Proof.
 intros A H G (R & U & X & n & L & E & M & ->).
 set (z:=p+q) in *. set (V:=trainOut q p d) in *.
 set (k:=pay z). set (b:=y-k).
 pose proof (upper q p d A H) as T.
 destruct (choose _ _ _ _ A R ltac:(pose proof (four_pos 0);lia) T G) as (Y & P & D).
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
End lin3e215_cut.

Module lin3e220_boundary.
Import lin3e51_wake lin3r_rules lin3b1_jump lin3d25_train lin3r19_jump lin3e190_merge lin3e191_boundary lin3e194_cut lin3e213_contact lin3e213_train
 lin3e213_pair lin3e215_cut lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition debt q s g := (Z.of_N (usedFN (evenF q) s s)-Z.of_nat g)%Z.
Definition endAt q p d B l r :=
 point q d B l (trainR (dts p) r).
Definition PairBoundary q p d B l r c :=
 Result (evenF q) (threshold q d) B /\ c=endAt q p d B l r.
Theorem signed_contact q s n g p l r :
 (s<=maxSN (evenF q))%N ->
 let d:=debt q s g in let B:=mass (evenF q) s n g in
 let dst:=endAt q p d B l r in
 scene (evenF q) s l n g (trainR (dts p) r) -[tm]->* dst /\
 PairBoundary q p d B l r dst.
Proof.
 intros H d B dst.
 pose proof (used_psi _ _ s (or_introl eq_refl : famOK (evenF q)) H (N.le_refl _)) as X.
 rewrite N.sub_diag in X.
 assert (E:offset (evenF q) s g=threshold q d).
 { unfold threshold,d,debt,offset. lia. }
 destruct (to_boundary (evenF q) _ B _ n _ l (trainR (dts p) r)
    (or_introl eq_refl) H E eq_refl) as (Y & P).
 exact (conj P (conj Y eq_refl)).
Qed.
Theorem select_contact q p d B l r c :
 PairBoundary q p d B l r c ->
 let j:=atJ q d in let h:=atH q d in
 ((0<d)%Z <-> (1<=j)%N) /\ ((d<=0)%Z <-> j=0%N) /\
 (j=0%N -> Z.of_nat h=(-d)%Z) /\
 ((0<d)%Z -> ready q d B).
Proof.
 intros (A & _) j h. unfold Result in A. cbv zeta in A.
 replace (deficit (evenF q) (threshold q d)) with d in A
   by (unfold deficit,threshold;ring).
 destruct A as (C & M & D & T).
 change (due q j h=d) in D.
 change (mass (evenF q) j (counter q d B) h=B) in M.
 change (cutoff (evenF q) j h (threshold q d)) in C.
 destruct C as (J & _). change ((d<=0)%Z /\ j=0%N /\ Z.of_nat h=(-d)%Z \/ (0<d)%Z /\ (1<=j)%N /\ h<=3 /\ (N.of_nat h<usedFN (evenF q) j 1)%N) in T.
 destruct T as [T|T]; (split;[lia|];split;[lia|];split;[lia|];intro S1).
 - lia.
 - destruct T as (_ & P & U & V). exact (conj (conj (conj P J) (conj V D)) (conj U M)).
Qed.
Theorem partial_pair q p d B l r c :
 PairBoundary q (S p) d B l r c ->
 5<=S p -> S p+3<=q<=2*S p -> (p4 q-3*p4 (S (S p))<d)%Z ->
 (0<d)%Z ->
 PairInv q (S p) d B l r c /\
 exists mid last, c -[tm]->* mid /\
 PairInv (S q) p (advance q p d) (carry B (gap p)) l r mid /\
 mid -[tm]->* last /\ tailState q (S p) d B l r last.
Proof.
 intros A P Q H D. destruct (scale_guard _ _ _ P Q H) as (R & G).
 destruct (select_contact _ _ _ _ _ _ _ A) as (_ & _ & _ & Y).
 assert (I:PairInv q (S p) d B l r c) by exact (conj R (conj (Y D) (proj2 A))).
 exact (conj I (across_train _ _ _ _ _ _ _ I G)).
Qed.
End lin3e220_boundary.

Module lin3e220_branches.
Import lin3e51_wake lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3d25_train lin3c3_marker lin3r19_jump lin3e190_merge
 lin3e213_contact lin3e35_kap lin3e20_zone lin3e212_merge lin3e212_short lin3e203_ret lin3e213_pair lin3e212_edge lin3e212_place lin3e9_inv
 lin3e220_boundary lin3m2_ahalf lin3w_wipe.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition remain q d := Z.to_nat (-d) - cOv q.
Definition released q p d n l Xs r :=
 walkS l Xs (N.of_nat (5+n))
   (WOv q *> [S0]^^(remain q d) *> trainR (dts p) r).
Theorem full_pair q p d B l Xs r c :
 PairBoundary q p d B (ls l (btoks Xs)) r c ->
 (d+Z.of_nat (cOv q)<=0)%Z ->
 let n:=B-(cellsFN (evenF q) 0+Z.to_nat (-d)) in
 Z.of_nat (remain q d)=(-d-Z.of_nat (cOv q))%Z /\
 c -[tm]->+ released q p d n l Xs r.
Proof.
 intros H A n. destruct (select_contact _ _ _ _ _ _ _ H) as (_ & J & G & _).
 assert (I:atJ q d=0%N) by (apply J;lia).
 specialize (G I). assert (L:atH q d=Z.to_nat (-d)) by lia.
 split;[unfold remain;lia|].
 rewrite (proj2 H). unfold endAt,point,counter. rewrite I,L. fold n.
 pose proof (bc_ovf_x q 0 l (btoks Xs) n (remain q d) (trainR (dts p) r) (Lp_pos q)) as R.
 replace (usedF (FE q tE) 0 0+cOv q+remain q d) with (Z.to_nat (-d)) in R
   by (unfold usedF,remain;rewrite Nat.sub_diag;cbn [Nat.mul Nat.add];lia).
 unfold scene,evenF. change 0%N with (N.of_nat 0). rewrite phiFN_eq. cbn [phiF fst snd].
 unfold released,walkS. rewrite Nat2N.id. unfold CHr in R.
 rewrite <- (app_nil_r (repeat Tp _)),rs_repP in R. exact R.
Qed.
Lemma count_zero q s g n d :
 (s<=maxSN (evenF q))%N -> debt q s g=d -> (d<=0)%Z ->
 mass (evenF q) s n g-(cellsFN (evenF q) 0+Z.to_nat (-d))=3*N.to_nat s+n.
Proof.
 intros J D H. pose proof (used_psi (evenF q) s s (or_introl eq_refl) J (N.le_refl _)) as A.
 rewrite N.sub_diag in A. unfold psi in A. unfold mass,debt in *. lia.
Qed.
Theorem early_contact ka a v rho n l y r :
 3<=ka -> shortfall ka a v rho n ->
 let q:=sizeM ka in let p:=countT ka in let d:=margin ka a v in
 let B:=total ka a v rho n in let X:=waiting ka a l in
 let dst:=hit ka a v rho n l y r in
 merged ka a l (N.of_nat (tailgap ka a v)) (mk6 *> end_train p y r) rho n -[tm]->* dst /\
 PairBoundary q p d B X (endpart y r) dst /\ (0<d)%Z.
Proof.
 intros K H q p d B X dst. destruct (ranges ka K) as (_ & T & _).
 destruct H as (I & D & _ & _ & _ & A).
 assert (J:(rho<=maxSN (evenF q))%N) by (change (rho<=LpN (PEof (PK ka))-1)%N;lia).
 pose proof (signed_contact q rho (N.to_nat n) (N.to_nat (avail ka a v)) p X (endpart y r) J) as R.
 cbv zeta in R.
 replace (debt q rho (N.to_nat (avail ka a v))) with d in R by
   (unfold d,margin,debt,q,sizeM,evenF,demand in *;lia).
 unfold dst,hit. rewrite split_train by (unfold p;lia).
 destruct R as (U & V). split;[exact U|]. split;[exact V|]. unfold d,margin. lia.
Qed.
End lin3e220_branches.

Module lin3e220_merge.
Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3r13_psi lin3r19_jump lin3e190_merge lin3e213_contact lin3e35_kap lin3e36_res lin3e20_zone
 lin3e212_merge lin3e213_pair lin3e115_entry lin3e83_law lin3e214_ceiling lin3e104_cst lin3e92_inv lin3e27_merge lin3e35_size lin3e35_mwin
 lin3e28_free lin3e212_cost lin3e20_asc lin3e9_unit lin3e9_inv lin3e35_wok lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition billM ka i j := lin3e212_merge.debit (PK ka) (remT ka i j).
Definition gainM ka i j :=
 (128*4^Z.of_nat (PK ka)+1)*remT ka i j+OGc (S (PK ka)) (KR (PK ka)) true.
Definition paidM ka i j rho n :=
 (rho<LpN (sizeM ka))%N /\
 Z.of_N (demand (PK ka) rho)=billM ka i j /\
 3*Z.of_N rho+Z.of_N n+3=gainM ka i j /\
 p4 (sizeM ka)<billM ka i j /\ 2*billM ka i j<3*p4 (sizeM ka).
Definition mergedM ka l Xs w r rho n :=
 scene (evenF (sizeM ka)) rho (ls l (btoks Xs)) (N.to_nat n) (w-4) r.
Theorem regular_merge ka i j l Xs w r s n :
 (3<=ka)%nat -> (2<=j)%nat -> valOKh ka i j -> bandR ka i j=true ->
 (4100<=w)%nat ->
 let P:=PK ka in let t:=remT ka i j in
 0<=t -> (s<=2*LpN (S P))%N -> 3*Z.of_N s+Z.of_N n=KR P-3*t ->
 Z.of_N (bOf (S P) s)=KR P-4*t ->
 exists rho m, paidM ka i j rho m /\
 Arr l Xs P s n (6*LpN P-4) (trainS P (N.of_nat w) r) -[tm]->+
 mergedM ka l Xs w r rho m.
Proof.
 intros K J V A W P t T Hs U Hb.
 unfold bandR in A. apply Z.leb_le in A. fold P t in A.
 pose proof (hhbc_K ka K) as Hh. pose proof (D0_K ka K) as ED.
 fold P in Hh,ED.
 assert (S1 : psi (FO (S P) tE) (LpN (S P) + 1) - psi (FO (S P) tE) 0 +
    Z.of_nat (lin3s3_fdesc.usedEndF (S P) t1) + Z.of_nat (cQ (S P)) < KR P - 4*t).
 { clear - Hh A. lia. }
 assert (S3:0<=2*4^Z.of_nat (S P)-(KR P+Cw (S P) true)+Z.of_N (6*LpN P-6)+4*t<=4^Z.of_nat P)
   by (rewrite ED;(clear - A P T t;lia)).
 destruct (mergeB_trail true P (ka+4) (hK ka) s n (KR P) t (clK ka) Hs Hb U S1 (band6 _ _ S3)
    (remT_resH ka K i j J V) ltac:(rewrite ED;exact (mwin_K ka K)))
   as (q & rho & m & EM & EP & OG & PE).
 cbv zeta in EP,PE. replace (2*S P+2)%nat with (PEof P) in EP by (unfold PEof;lia). subst q.
 destruct (lin3e17_valb.mergeB_ok (S P) s n _ _ _ rho m (N.of_nat w) (ls l (btoks Xs)) r
    EM ltac:(lia)) as (_ & I & Run).
 exists rho,m. split.
 - unfold paidM,billM,sizeM,gainM. fold P t. split;[exact I|]. split.
   + unfold demand,lin3e212_merge.debit.
     rewrite (used_psi (FE (PEof P) tE) rho rho (or_introl eq_refl)
       ltac:(change (rho<=LpN (PEof P)-1)%N;clear - I;lia) (N.le_refl _)).
     rewrite N.sub_diag,PE. reflexivity.
   + split;[exact OG|]. rewrite p4_eq. split.
     * exact (merge_floor P (szPL ka 0 K) t T).
     * pose proof (PZ ka K). pose proof (lZ ka K).
       apply (ceiling P (szPL ka 0 K) t);[unfold P,PK;(clear - H H0 P;lia)|(clear - A P t;lia)].
 - replace (N.to_nat (N.of_nat w-4)) with (w-4)%nat in Run by lia. exact Run.
Qed.
End lin3e220_merge.

Module lin3e220_choice.
Import lin3e51_wake lin3r_rules lin3r_round lin3b1_jump lin3d25_train lin3e190_merge lin3e213_contact lin3e212_merge lin3e213_pair lin3e9_inv
 lin3e220_boundary lin3e220_merge lin3e220_branches lin3m2_ahalf.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition signedM ka i j w := (billM ka i j+4-Z.of_nat w)%Z.
Definition massM ka rho m w :=
 mass (evenF (sizeM ka)) rho (N.to_nat m) (w-4).
Definition countM ka i j := Z.to_nat (gainM ka i j-3).
Definition residueM ka i j w := remain (sizeM ka) (signedM ka i j w).
Theorem choose_merge ka i j rho m w l Xs p r :
 paidM ka i j rho m -> 4<=w ->
 let q:=sizeM ka in let d:=signedM ka i j w in let B:=massM ka rho m w in
 let X:=ls l (btoks Xs) in let c:=endAt q p d B X r in
 mergedM ka l Xs w (trainR (dts p) r) rho m -[tm]->* c /\
 PairBoundary q p d B X r c /\
 ((Z.of_nat w<billM ka i j+4)%Z <-> (1<=atJ q d)%N) /\
 ((billM ka i j+4<=Z.of_nat w)%Z <-> atJ q d=0%N) /\
 ((d+Z.of_nat (cOv q)<=0)%Z ->
    Z.of_nat (residueM ka i j w)=(-d-Z.of_nat (cOv q))%Z /\
    c -[tm]->+ released q p d (countM ka i j) l Xs r).
Proof.
 intros (I & D & G & _) W q d B X c.
 assert (J:(rho<=maxSN (evenF q))%N) by (change (rho<=LpN (sizeM ka)-1)%N;lia).
 assert (E:debt q rho (w-4)=d).
 { unfold debt,d,signedM,q,evenF,sizeM,demand in *. lia. }
 pose proof (signed_contact q rho (N.to_nat m) (w-4) p X r J) as P.
 cbv zeta in P. rewrite E in P. fold B in P. destruct P as (U & H).
 split;[exact U|]. split;[exact H|].
 destruct (select_contact _ _ _ _ _ _ _ H) as (A & A0 & _).
 split;[unfold d,signedM in *;lia|]. split;[unfold d,signedM in *;lia|].
 intro Z0. pose proof (full_pair q p d B l Xs r c H Z0) as V.
 cbv zeta in V. replace (B-(cellsFN (evenF q) 0+Z.to_nat (-d))) with (countM ka i j) in V.
 - exact V.
 - unfold B,massM. fold q. rewrite (count_zero _ _ _ _ _ J E ltac:(lia)).
   unfold countM. lia.
Qed.
End lin3e220_choice.
