(* 19 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c3_to_d28_climb d0_to_e12_ret d31_to_e16_pi d40_to_r20_jumpc e106_to_e194_cut
 e115_to_e362_gate e116_to_e208_marker e126_to_e402_gate e12_to_e17_bval e131_to_e197_turn e17_to_f74_low e196_to_e205_collision e197_bounds_to_dash
 e197_to_e213_contact e213_to_e220_choice e26_to_e485_digits e27_to_e28_merge e30_to_e40_chk e33_to_e115_p10 e35_to_e702_cancel e36_to_e78_old
 e39_to_e365_tight e74_to_e196_spill e82_to_e90_run e83_to_e89_tokj e84_to_zq_form e89_to_e701_range e92_to_e509_factor e93_to_e612_life
 m1_to_m2_reent.
From L3 Require lin3zq_rear.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e213_five.
Import lin3r_rules lin3c3_marker lin3e35_kap lin3e209_supply lin3e212_short lin3e203_ret lin3e36_resK lin3e213_pair lin3e210_pair lin3e212_edge
 lin3e115_entry lin3e93_sweep.
Local Open Scope nat_scope.
Theorem pair_loop ka nn a v l y r :
 3<=ka -> fitsK ka nn -> a+4<=nn -> EntryOKb ka a=true ->
 (p4 (S (tsize (P0K ka)))<=Z.of_nat v<=3*p4 (S (tsize (P0K ka))))%Z ->
 exists rho n mid last, shortfall ka a v rho n /\
 atNext ka a v (two_more ka a l) (end_train (countT ka) y r) -[tm]->+
 hit ka a v rho n l y r /\ mergeTrace ka a v rho n l y r mid last /\
 atNext ka a v (two_more ka a l) (end_train (countT ka) y r) -[tm]->+ last.
Proof.
 intros K F N G V.
 destruct (pair_short ka nn a v l (end_train (countT ka) y r) K F N G V) as (rho & n & H & P).
 destruct (merge_contact _ _ _ _ _ l y r K H) as (mid & last & M).
 pose proof (proj2 (contact_law _ _ _ _ _ H) l (mk6 *> end_train (countT ka) y r)) as R.
 pose proof (progress_evstep_trans _ _ _ _ P R) as T.
 exists rho,n,mid,last. split;[exact H|]. split;[exact T|]. split;[exact M|].
 destruct M as (_ & X & _ & Y & _).
 exact (progress_evstep_trans _ _ _ _ T (evstep_trans _ _ _ _ X Y)).
Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque P0K sizeM tsize PK firstT.
End lin3e213_five.

Module lin3e214_five.
Import lin3e35_kap lin3e36_res lin3e20_zone lin3e209_supply lin3e213_pair.
Local Open Scope nat_scope.
Lemma train_sizes ka : 3<=ka ->
 10<=countT ka /\ countT ka<=sizeM ka<=3*countT ka.
Proof.
 intro K. pose proof (PZ ka K). pose proof (lZ ka K).
 unfold countT,tsize,sizeM,PEof,PK. lia.
Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque P0K sizeM tsize PK firstT.
End lin3e214_five.

Module lin3e215_five.
Import lin3r_rules lin3e35_kap lin3e209_supply lin3e212_short lin3e203_ret lin3e36_resK lin3e213_pair lin3e210_pair lin3e212_edge lin3e115_entry
 lin3e213_five lin3e214_end lin3e214_five lin3e215_cut lin3e93_sweep.
Local Open Scope nat_scope.
Definition stopped ka a v rho n l y r :=
 stopO (sizeM ka) (countT ka) (margin ka a v) (total ka a v rho n)
   (waiting ka a l) y r.
Definition landed ka a v rho n y :=
 testO (sizeM ka) (countT ka) (margin ka a v) (total ka a v rho n) y.
Theorem pair_stop ka nn a v l y r :
 3<=ka -> fitsK ka nn -> a+4<=nn -> EntryOKb ka a=true ->
 (p4 (S (tsize (P0K ka)))<=Z.of_nat v<=3*p4 (S (tsize (P0K ka))))%Z ->
 (p4 (countT ka)<=Z.of_nat y)%Z ->
 exists rho n mid last, shortfall ka a v rho n /\
 mergeTrace ka a v rho n l y r mid last /\
 landed ka a v rho n y /\
 atNext ka a v (two_more ka a l) (end_train (countT ka) y r) -[tm]->+
   stopped ka a v rho n l y r.
Proof.
 intros K F A G V Y.
 destruct (pair_loop ka nn a v l y r K F A G V) as (rho & n & mid & last & H & _ & T & L).
 pose proof T as (_ & _ & _ & _ & R).
 destruct (dv_stop _ _ _ _ _ _ _ _ (train_sizes ka K) (high ka a v K G) Y R)
  as (J & P).
 exists rho,n,mid,last. exact (conj H (conj T (conj J (progress_evstep_trans _ _ _ _ L P)))).
Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque P0K sizeM tsize PK firstT.
End lin3e215_five.

Module lin3e216_gap.
Import List Arith NArith ZArith Lia Individual62 ES_v3 lin3t_round lin3e35_kap lin3e36_res lin3b1_jump lin3r20_round lin3e136_gap lin3r20_jumpc
 lin3e196_short lin3e190_merge lin3e204_marker lin3e204_room lin3e38_lvk lin3e205_arrival lin3e205_pair lin3e208_value lin3e208_gaps lin3e209_drop
 lin3e197_turn lin3e197_dash lin3e201_apply lin3e203_ret lin3e203_parent lin3e204_end lin3e209_supply lin3e216_room lin3e213_train lin3e213_contact
 lin3e213_pair lin3e20_zone lin3e214_end lin3e215_cut lin3e93_sweep ListNotations.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma gap_ceiling ka i x y u c :
 3<=ka -> S (S (S i))<=i0K ka -> c<=4 ->
 (0<=backI (PbK ka) (atV ka i) x)%Z ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 afterV ka i x y u c<=y.
Proof.
 intros K J C H U.
 pose proof (before_train ka _ u c K J C U) as T.
 pose proof (high_value ka _ K J) as F.
 pose proof (PZ ka K). pose proof (lZ ka K).
 unfold afterV. cbv zeta.
 pose proof (grown (P0K ka) (arriveV ka (S (S i))-Z.of_nat (gap4 ka (S (S i)) u c))%Z ltac:(lia) ltac:(lia)) as L.
 pose proof (four_pos (S (tsize (P0K ka)))).
 pose proof (four_pos (S (S (PbK ka)))).
 unfold remains,beyondDb,gdead,endI,postI. lia.
Qed.
Lemma scale_room n :
 let ka:=S (S n)+2 in let p:=sizeV (t0 n) in let z:=countT ka+sizeM ka in
 10<=p /\ p+4<=z /\ (3*p4 (S p)<=p4 z)%Z.
Proof.
 intros ka p z. destruct (sizes n) as (H & M & _).
 assert (10<=p /\ p+4<=z).
 { unfold p,z,ka,sizeV,countT,tsize,sizeM,PEof,PK. unfold wide in M. lia. }
 split;[lia|]. split;[lia|].
 pose proof (compare_p4 (S (S p)) z ltac:(lia)) as Q.
 rewrite base_scale in Q. pose proof (four_pos (S p)). lia.
Qed.
Lemma next_reserve q p d y t :
 10<=p /\ p<=q<=3*p -> (2*value q d<3*p4 q)%Z ->
 t+4<=p+q -> (Z.of_nat y<=p4 (p+q))%Z ->
 let z:=p+q in
 (p4 t+16*Z.of_nat (S z)+24 <=nextV z (trainOut q p d) y)%Z.
Proof.
 intros A H L Y z. pose proof (lin3e214_end.upper _ _ _ A H) as T.
 pose proof (compare_p4 t z ltac:(unfold z;lia)).
 pose proof (lin3e38_lvk.p4_lin z ltac:(unfold z;lia)) as M.
 rewrite <-p4_eq in M. unfold nextV,dvValue. fold z in T,Y. lia.
Qed.
Import Individual62 ES_v3 lin3t_round lin3b1_jump lin3r13_psi List Arith Lia NArith ZArith Bool lin3e93_sweep lin3r20_round lin3r20_jumpc
 lin3e190_merge lin3e194_cut.
Lemma high_index z V y B :
 Result (familyO z) (lin3e215_cut.posO z V y) B ->
 (16*Z.of_nat (S z)+24<=nextV z V y)%Z ->
 (LpN (S z)+1 < stopAt (familyO z) (lin3e215_cut.posO z V y))%N.
Proof.
 intros ((J & E & _) & _) T.
 set (j:=stopAt (familyO z) (lin3e215_cut.posO z V y)) in *.
 unfold offset,psi,lin3e215_cut.posO,familyO in E.
 change (bias [0] (S z) tE) with (Kc (FO (S z) tE) 0) in E.
 unfold Kc in E.
 change (offR (FO (S z) tE) 0) with (LpN (S z)+1)%N in E.
 cbn [levF baseF tlen tc length] in E. lia.
Qed.
End lin3e216_gap.

Module lin3e216_five.
Import lin3e51_wake Individual62 ES_v3 lin3t_round lin3b1_jump lin3r13_psi List Arith Lia NArith ZArith Bool lin3d25_train lin3c3_marker
 lin3e190_merge lin3e194_cut lin3e213_contact lin3e213_train lin3e203_ret lin3e213_pair lin3e212_edge lin3e115_entry lin3e214_end lin3e214_five
 lin3e215_cut lin3e216_gap lin3e215_five lin3e93_sweep ListNotations.
Local Open Scope nat_scope.
Definition oddU q d := (d+psi (FO q tE) 0)%Z.
Definition oddValue q d := (oddU q d-bias [0%nat] q tE)%Z.
Definition PairInvO q p d B l r c :=
 let F:=FO q tE in let U:=oddU q d in let j:=stopAt F U in
 Result F U B /\ (LpN q+1<j)%N /\ (0<d)%Z /\
 (p4 p+16*Z.of_nat q+24<=oddValue q d)%Z /\
 c=boundary F U B l (trainR (dts p) r).
Definition newDebt q p d y :=
 deficit (familyO (p+q)) (posO (p+q) (trainOut q p d) y).
Theorem next_contact q p d B y t l h r :
 10<=p /\ p<=q<=3*p -> (2*value q d<3*p4 q)%Z ->
 1<=t -> t+4<=p+q -> (Z.of_nat y<=p4 (p+q))%Z ->
 testO q p d B y ->
 PairInvO (S (p+q)) t (newDebt q p d y) (massO p B y) l (endpart h r)
   (stopO q p d B l y (mk6 *> end_train t h r)).
Proof.
 intros A H T L G R.
 pose proof (next_reserve _ _ _ _ _ A H L G) as X.
 pose proof (four_pos t).
 pose proof (high_index (p+q) (trainOut q p d) y (massO p B y) R ltac:(lia)) as J.
 unfold PairInvO,oddValue. cbv zeta.
 assert (E:oddU (S (p+q)) (newDebt q p d y)=posO (p+q) (trainOut q p d) y)
  by (unfold oddU,newDebt,deficit,familyO;ring).
 rewrite E. split;[exact R|]. split;[exact J|]. split.
 - unfold newDebt. unfold testO,Result in R. cbv zeta in R.
   destruct R as (_ & _ & _ & [Z|Z]);lia.
 - split;[unfold posO;lia|]. unfold stopO. rewrite split_train by exact T. reflexivity.
Qed.
Definition height ka := countT ka+sizeM ka.
Lemma two_inputs ka a v rho n l y t h r :
 3<=ka -> EntryOKb ka a=true ->
 1<=t -> t+4<=height ka -> (Z.of_nat y<=p4 (height ka))%Z ->
 landed ka a v rho n y ->
 PairInvO (S (height ka)) t (newDebt (sizeM ka) (countT ka) (margin ka a v) y)
   (massO (countT ka) (total ka a v rho n) y)
   (waiting ka a l) (endpart h r)
   (stopped ka a v rho n l y (mk6 *> end_train t h r)).
Proof.
 intros K A L D G J.
 exact (next_contact _ _ _ _ _ _ _ _ _
    (train_sizes ka K) (high ka a v K A) L D G J).
Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K sizeM lin3e209_supply.tsize lin3e35_kap.PK firstT.
End lin3e216_five.

Module lin3e217_train.
Import lin3e17_val lin3e116_abs lin3r_rules lin3t_round lin3b1_jump lin3e82_word lin3e17_any lin3e15_psi lin3s7_blk lin3e107_cfold lin3e190_merge
 lin3e194_cut lin3e213_contact lin3e38_lvk lin3e213_train lin3e35_kap lin3e20_zone lin3e209_supply lin3e213_pair lin3e215_cut lin3e203_parent
 lin3e201_apply lin3e216_five lin3e93_sweep.
Local Open Scope nat_scope.
Lemma front_block q j h d :
 (LpN q+1<j<=maxSN (FO q tE))%N ->
 offset (FO q tE) j h=oddU q d ->
 exists W, Rep (KE,[0],q,oddValue q d) W (N.of_nat h) /\
 cl KE [0] W=cellsFN (FO q tE) j /\
 forall l n r, scene (FO q tE) j l n h r=cfgK KE [0] W l n ([S0]^^h *> r).
Proof.
 intros (J & T) E. change (j<=2*LpN q)%N in T.
 set (i:=(j-(LpN q+1))%N). set (W:=blkN q i).
 assert (B:(i<LpN q)%N) by (unfold i;lia).
 assert (L:length W=q) by apply blkN_length.
 assert (X:idx W=i) by (unfold idx,W; rewrite valW_blkN by exact B;lia).
 assert (D:degree [0] q W=j).
 { change (idx W+(LpN q+1)=j)%N. unfold i in X. lia. }
 destruct (identify [0] q tE W eq_refl (blk_okG _ _ B) L
      ltac:(unfold i in X;lia) (or_introl eq_refl)) as (_ & _ & C & P).
 rewrite D in C,P. change (normal [0] q tE) with (FO q tE) in C,P.
 exists W. split.
 - split;[intro Y;rewrite Y in L;cbn in L;subst q;change (LpN 0) with 1%N in *;lia|].
   split;[exact L|]. split;[reflexivity|].
   unfold Eh,oddValue. unfold offset in E. change (hv [0]) with 0%Z. lia.
 - split.
   + unfold cellsFN. rewrite C. reflexivity.
   + intros l n r. unfold scene. rewrite C. reflexivity.
Qed.
Lemma marker0 q p d :
 reserve q (S p) d -> (bres (value q d)=2 \/ 16*q+24<=gap p) ->
 vmk (KE,[0],q,value q d) (6*lin3e0_fastphi.LpF p) =
 Some (KE,[0],S q,value (S q) (advance q p d)).
Proof.
 intros (Q & A) G. pose proof (four_pos (S p)).
 unfold vmk,lval. change (hv [0]) with 0%Z. rewrite next_value,sixLz,<-p4_eq.
 pose proof (gapZ p). destruct (bres_spec (value q d)) as (u & D & T).
 destruct (bres (value q d)) as [|[|[|[|t]]]];try lia;
 repeat match goal with |- context[(?a <=? ?b)%Z] => rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end;
 cbn [andb];f_equal;f_equal;ring.
Qed.
Definition tollOK q p I := bres I=2 \/ 16*q+24<=gap (p-1).
Lemma train0 p : forall q d, reserve q p d -> tollOK q p (value q d) ->
 vtrain (KE,[0],q,value q d) (dtsN p) =
 Some (KE,[0],p+q,trv p (value q d)) /\
 bres (trv p (value q d))=2 /\
 (p4 0+16*Z.of_nat (p+q)+24<=trv p (value q d))%Z.
Proof.
 induction p as [|p IH];intros q d H R.
 - destruct R as [R|R];[|change (16*q+24<=6) in R;lia].
   cbn [dtsN vtrain trv Nat.add]. exact (conj eq_refl (conj R (proj2 H))).
 - specialize (IH _ _ (reserve_step q p d H) (or_introl (next_residue q p d))).
   rewrite next_value,p4_eq in IH. replace (S p+q) with (p+S q) by lia.
   unfold tollOK in R. replace (S p-1) with p in R by lia.
   rewrite dtsN_S. cbn [vtrain trv]. rewrite (marker0 q p d H R),next_value,p4_eq.
   exact IH.
Qed.
Definition tail0 q p d B l r c :=
 let V:=trv p (oddValue q d) in let z:=p+q in
 bres V=2 /\ (p4 0+16*Z.of_nat z+24<=V)%Z /\
 exists X n, length X=z /\ Ew X=(V+2)%Z /\
  n+cl KE [0] X+2=B+trainMass p /\
  c=cfgK KE [0] X l n ([S0]^^2 *> r).
Theorem older_train q p d B l r c :
 PairInvO q p d B l r c -> tollOK q p (oddValue q d) ->
 exists c', c -[tm]->* c' /\ tail0 q p d B l r c'.
Proof.
 intros (((J & E & _) & M & _) & H & D & A & ->) G.
 set (F:=FO q tE) in *. set (U:=oddU q d) in *.
 set (j:=stopAt F U) in *. set (h:=remGap F U) in *.
 set (n:=B-(cellsFN F j+h)) in *.
 destruct (front_block q j h d (conj H J) E) as (W & RX & C & Q).
 assert (L:1<=q).
 { change (j<=2*LpN q)%N in J. destruct q;[change (LpN 0) with 1%N in J,H;lia|lia]. }
 set (a:=(oddValue q d-lin3e213_contact.base q)%Z).
 assert (Y:value q a=oddValue q d) by (unfold value,a;ring).
 assert (T:reserve q p a) by (split;[exact L|rewrite Y;exact A]).
 rewrite <-Y in G.
 destruct (train0 p q a T G) as (P & R & K).
 rewrite Y in P,R,K.
 destruct (vtrainC_ok _ _ _ P _ _ RX l n r) as
   (W1 & G1 & n1 & M1 & P1 & L1).
 set (V:=trv p (oddValue q d)) in *.
 assert (I:(lval [0%nat] (p+q) V=V+2)%Z).
 { unfold lval. rewrite R. change (hv [0]) with 0%Z. lia. }
 destruct (landingC _ _ _ _ _ _ M1 ltac:(pose proof (four_pos 0);lia))
   as (X & _ & LX & _ & EX & Reach).
 destruct (Reach l n1 r) as (n2 & P2 & L2).
 rewrite R in P2,L2. rewrite I in EX.
 cbn [clS] in L1. rewrite C,Nat2N.id in L1.
 unfold mass in M. rewrite dts_dtsN,Nat2N.id in P1.
 unfold boundary. fold F U j h n. rewrite Q.
 eexists. split;[eapply evstep_trans;[exact P1|exact P2]|].
 split;[exact R|]. split;[exact K|]. exists X,n2.
 split;[exact LX|]. split;[exact EX|]. split;[|reflexivity]. unfold trainMass. rewrite L2,L1. fold F. rewrite M. reflexivity.
Qed.
Lemma older_sizes n :
 let q:=S (height (S (S n)+2)) in let p:=sizeV (t0 n) in
 q=2*p+4 /\ p+q=21*t0 n+55 /\ 16*q+24<=gap (p-1).
Proof.
 intros q p.
 destruct (lin3e201_apply.sizes n) as (H & L & _).
 assert (A:q=2*p+4).
 { unfold q,p,height,sizeM,countT,tsize,PEof,PK,sizeV. unfold lin3e197_dash.wide in L. lia. }
 split;[exact A|]. split;[unfold p,sizeV in *;lia|].
 pose proof (gapZ (p-1)) as G. replace (S (p-1)) with p in G by (unfold p,sizeV;lia).
 pose proof (lin3e38_lvk.p4_lin p ltac:(unfold p,sizeV;lia)) as D.
 rewrite <-p4_eq in D. assert (10<=p) by (unfold p,sizeV;lia). lia.
Qed.
Theorem second_train n d B l r c :
 let q:=S (height (S (S n)+2)) in let p:=sizeV (t0 n) in
 PairInvO q p d B l r c ->
 exists out, c -[tm]->* out /\ tail0 q p d B l r out.
Proof.
 intros q p A. apply (older_train _ _ _ _ _ _ _ A).
 right. exact (proj2 (proj2 (older_sizes n))).
Qed.
End lin3e217_train.

Module lin3e217_five.
Import lin3e203_parent lin3e201_apply lin3e202_five lin3e216_five lin3e217_train String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e209_supply.tsize lin3e35_kap.PK lin3e213_pair.firstT.
Theorem both_size : sizeV (t0 1)+S (height 5)=82417.
Proof.
 pose proof (proj1 (proj2 (older_sizes 1))) as H.
 rewrite lin3e202_five.five_t in H.
 change (sizeV (t0 1)+S (height 5)=82417).
 rewrite lin3e202_five.five_t.
 change (sizeV 3922+S (height 5)=21*3922+55) in H.
 rewrite H. vm_compute. reflexivity.
Qed.
End lin3e217_five.

Module lin3e218_limit.
Import lin3e116_abs lin3e82_word lin3e194_cut lin3e213_train lin3e214_end lin3e215_cut lin3e216_five lin3e126_foldz lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition fee z := 4*(mdeZ (Z.of_nat z)+1)+12*Z.of_nat z+24.
Definition credit z V := 32*p4 z-8*(V+2).
Definition bill z := fee z+12*Z.of_nat (S (S z))+16.
Lemma bill_bound p q : (10<=p)%nat -> (q<=2*p+4)%nat ->
 bill (p+q)<=p4 p.
Proof.
 intros P Q. pose proof (scale_square _ P).
 unfold bill,fee,mdeZ. rewrite !Nat2Z.inj_succ,!Nat2Z.inj_add. nia.
Qed.
Lemma discount p q I :
 I+2<=4*p4 q-1 ->
 8*p4 p<=credit (p+q) (trv p I).
Proof.
 intro H. pose proof (four_pos p).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) H).
 pose proof (trv_formula p I).
 unfold credit. rewrite p4plus. nia.
Qed.
Lemma reset_value q p d g :
 oddValue (S (p+q)) (newDebt q p d g) =
 nextV (p+q) (trainOut q p d) g.
Proof. unfold oddValue,oddU,newDebt,deficit,familyO,posO. ring. Qed.
Theorem second_credit q p d g t :
 (10<=t)%nat -> (S (p+q)<=2*t+4)%nat ->
 0<=trainOut q p d ->
 let z:=(t+S (p+q))%nat in
 let I:=oddValue (S (p+q)) (newDebt q p d g) in
 bill z<=credit z (trv t I).
Proof.
 intros T Q H z I. pose proof (bill_bound _ _ T Q) as A.
 pose proof (four_pos t). unfold z,I. rewrite reset_value.
 eapply Z.le_trans;[|apply discount].
 - lia.
 - unfold nextV,dvValue. rewrite fourS. lia.
Qed.
Lemma fee_nonneg z : 0<=fee z.
Proof. unfold fee,mdeZ. nia. Qed.
Lemma select0 z V :
 bres V=2%nat -> 2<=V -> bill z<=credit z V ->
 let k:=Z.to_nat (fee z) in
 Z.of_nat k=fee z /\
 vendV (KE,[0%nat],z,V) (N.of_nat k) =
 Some (KE,[],S (S z),credit z V-Z.of_nat k).
Proof.
 intros R H P k. pose proof (fee_nonneg z).
 assert (E:Z.of_nat k=fee z) by (unfold k;lia).
 split;[exact E|].
 unfold vendV,lval. rewrite R,nat_N_Z. change (hv [0%nat]) with 0.
 unfold bill,credit in P. unfold fee in P,E.
 change (Z.of_nat 0) with 0. change (Z.of_nat 2) with 2.
 destruct (bres_spec V) as (u & D & B).
 repeat match goal with |- context[(?a <=? ?b)%Z] =>
   rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end.
 cbn [andb]. unfold credit. f_equal. f_equal. ring.
Qed.
End lin3e218_limit.

Module lin3e218_space.
Import lin3e136_gap lin3e213_train lin3e203_ret lin3e203_parent lin3e201_apply lin3e201_law lin3e202_five lin3e216_five lin3e216_room lin3e217_five
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition ample z g := (1024*p4 z<=Z.of_nat g)%Z.
Definition slack z h := (256*p4 z<=Z.of_nat h)%Z.
Lemma slack_bound t z V g :
 20<=t -> sizeV t<=z -> ample z g ->
 (V<=p4 (S (sizeV t)))%Z ->
 slack z (remains (sizeV t) V (g-needed t)).
Proof.
 intros P Z0 G B.
 pose proof (frozen_bound _ P) as F.
 pose proof (compare_p4 (front t) z ltac:(unfold front,sizeV in *;lia)).
 pose proof (compare_p4 (sizeV t) z Z0).
 pose proof (p4_Lp (sizeV t-1)) as L.
 replace (S (sizeV t-1)) with (sizeV t) in L by (unfold sizeV;lia).
 pose proof (four_pos z).
 unfold ample in G. unfold frozenLen in F. rewrite fourS in B.
 unfold slack,remains,gdead. rewrite fourS. lia.
Qed.
Lemma binary_room z b g :
 (2*N.of_nat z+10<=b)%N -> (N.shiftl 1 b<=g)%N ->
 ample z (N.to_nat g).
Proof.
 intros Z0 H. unfold ample,p4.
 rewrite Z.shiftl_mul_pow2,Z.mul_1_l by lia.
 replace 1024%Z with (2^10)%Z by reflexivity.
 rewrite <-Z.pow_add_r by lia.
 rewrite N.shiftl_mul_pow2,N.mul_1_l in H.
 apply N2Z.inj_le in H. rewrite N2Z.inj_pow in H.
 eapply Z.le_trans;[|replace (Z.of_nat (N.to_nat g)) with (Z.of_N g) by lia;exact H].
 apply Z.pow_le_mono_r;lia.
Qed.
Lemma level_room rear : lin3zq_rear.rear_ok rear -> ample (sizeV (t0 1)+S (height 5)) (N.to_nat rear).
Proof.
 intro R. rewrite both_size.
 eapply binary_room;[|exact (lin3zq_rear.at_least rear 500000 R ltac:(lia))].
 apply N.leb_le. vm_compute. reflexivity.
Qed.
End lin3e218_space.

Module lin3e218_zero.
Import lin3e116_abs lin3r_rules lin3t_round lin3b1_jump lin3r13_psi lin3e82_word lin3e107_cfold lin3e190_merge lin3e191_boundary lin3e213_contact
 lin3e38_lvk lin3e82_tok lin3e213_train lin3e213_pair lin3e216_five lin3e217_train lin3e126_foldz lin3e218_space lin3e218_limit lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition width0 z := S (S z).
Definition free0 z V h :=
 Z.to_nat (Z.of_nat h+lin3e213_contact.base (width0 z)-credit z V).
Definition count0 z V b :=
 Z.to_nat (Z.of_nat b+10+credit z V+bias [] (width0 z) tE).
Definition zero0 z V b l h r :=
 scene (evenF (width0 z)) 0 l (count0 z V b) (free0 z V h) r.
Lemma space0 z V h :
 10<=z -> (2<=V)%Z -> (bill z<=credit z V)%Z -> slack z h ->
 let k:=Z.to_nat (fee z) in let q:=width0 z in
 k+12*q<=h /\ (12*Z.of_nat q<=credit z V-Z.of_nat k)%Z /\
 (Z.of_nat (free0 z V h)=Z.of_nat h+lin3e213_contact.base q-credit z V)%Z /\
 (200*p4 z<=Z.of_nat (free0 z V h))%Z.
Proof.
 intros Z0 L C G k q.
 pose proof (fee_nonneg z).
 pose proof (lin3e38_lvk.p4_lin _ ltac:(exact (Nat.le_trans 5 10 z ltac:(lia) Z0))) as P.
 rewrite <-p4_eq in P.
 pose proof (base_range q).
 unfold slack in G. unfold bill in C.
 unfold free0,credit,k,q,width0 in *. lia.
Qed.
Lemma zero_balance z V b h :
 (Z.of_nat (free0 z V h)=Z.of_nat h+lin3e213_contact.base (width0 z)-credit z V)%Z ->
 let F:=evenF (width0 z) in let g:=free0 z V h in
 cutoff F 0 g (credit z V-Z.of_nat h+bias [] (width0 z) tE)%Z /\
 b+(10+h)-(cellsFN F 0+g)=count0 z V b.
Proof.
 intros H F g. unfold lin3e213_contact.base in H. fold F g in H.
 split.
 - split;[apply N.le_0_l|]. split;[unfold offset;lia|left;reflexivity].
 - unfold count0. unfold psi in H. lia.
Qed.
Theorem clear_dv q p d B l r h last :
 let z:=p+q in let V:=trv p (oddValue q d) in
 10<=z -> (bill z<=credit z V)%Z -> slack z h ->
 tail0 q p d B l (endpart h r) last ->
 (200*p4 z<=Z.of_nat (free0 z V h))%Z /\
 last -[tm]->* zero0 z V (B+trainMass p) l h r.
Proof.
 intros z V Z0 C A (R & U & X & n & L & E & M & ->).
 fold z V in U. fold V in E,R. fold z in L.
 assert (Y:(2<=V)%Z) by (pose proof (four_pos 0);lia).
 destruct (space0 _ _ _ Z0 Y C A) as (G & GV & H & F).
 split;[exact F|].
 destruct (select0 z V R Y C) as (J & T).
 set (k:=Z.to_nat (fee z)) in *. set (a:=h-k).
 assert (Z1:k+a=h) by (unfold a;lia).
 assert (RX:Rep (KE,[0],z,V) X 2).
 { split;[intro B0;rewrite B0 in L;cbn in L;lia|]. split;[exact L|].
   split;[reflexivity|]. unfold Eh. change (hv [0]) with 0%Z. lia. }
 destruct (vendVC_ok _ _ _ T _ _ RX l n ([S0]^^a *> r)) as (W & i & m & D & P & Q).
 rewrite Nat2N.id in P,Q. cbn [clS] in Q. destruct D as (NE & WQ & HK & EW).
 unfold Eh in EW. change (hv []) with 0%Z in EW.
 set (b:=B+trainMass p) in *.
 assert (DW:data KE [] (width0 z) (credit z V-Z.of_nat h) (b+(10+h)) W m (N.to_nat i+a)).
 { split;[exact NE|]. split;[exact HK|]. split;[exact WQ|].
   split;[split;rewrite WQ;unfold width0 in *;(clear - EW G GV V Z0 Z1 a k z;lia)|]. split;[(clear - EW V Z1 a k z;lia)|unfold full;(clear - M Q Z1 a b k;lia)]. }
 destruct (zero_balance z V b h H) as (Cut & Eq).
 pose proof (converge KE _ _ _ _ _ _ _ l r 0 (free0 z V h)
   ltac:(discriminate) DW Cut) as O.
 unfold packet in O. cbn [normal kT] in O. unfold evenF in Eq. rewrite zsplit,Eq in O.
 unfold endpart. rewrite <-Z1 at 1. rewrite zsplit.
 eapply evstep_trans;[exact P|exact O].
Qed.
End lin3e218_zero.

Module lin3e218_return.
Import lin3e116_abs lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3e190_merge lin3e213_contact lin3e213_train
 lin3e212_merge lin3e203_ret lin3e213_pair lin3e212_edge lin3e115_entry lin3e83_law lin3e215_cut lin3e216_gap lin3e203_parent lin3e201_apply
 lin3e216_five lin3e217_train lin3e218_space lin3e218_limit lin3e218_zero lin3e9_inv lin3m2_ahalf lin3w_wipe lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition residue0 z V h := free0 z V h - cOv (width0 z).
Definition frozen0 z g r := WOv (width0 z) *> [S0]^^g *> r.
Definition returned0 z V b l X h r :=
 walkS l [X] (N.of_nat (5+count0 z V b))
     (frozen0 z (residue0 z V h) r).
Lemma from_zero z V b l X h r :
 (200*p4 z<=Z.of_nat (free0 z V h))%Z ->
 (196*p4 z<=Z.of_nat (residue0 z V h))%Z /\
 zero0 z V b (ls l (btoks [X])) h r -[tm]->+ returned0 z V b l X h r.
Proof.
 intro R. set (q:=width0 z) in *.
 pose proof (proj1 (cOv_spec q)).
 pose proof (four_pos z).
 unfold residue0. fold q. split;[lia|].
 set (g:=free0 z V h-cOv q).
 pose proof (bc_ovf_x q 0 l (btoks [X]) (count0 z V b) g r (Lp_pos q)) as A.
 replace (usedF (FE q tE) 0 0+cOv q+g) with (free0 z V h) in A by
   (unfold usedF,g;rewrite Nat.sub_diag;cbn [Nat.mul Nat.add];lia).
 unfold zero0,scene,evenF. fold q.
 change 0%N with (N.of_nat 0). rewrite phiFN_eq. cbn [phiF fst snd].
 unfold returned0,walkS,residue0,frozen0. rewrite Nat2N.id. fold q g.
 unfold CHr in A. rewrite <- (app_nil_r (repeat Tp _)),rs_repP in A. exact A.
Qed.
Definition depth n := sizeV (t0 n)+S (height (S (S n)+2)).
Definition E2 ka a v g :=
 newDebt (sizeM ka) (countT ka) (margin ka a v) g.
Definition outputV n a v g :=
 let ka:=S (S n)+2 in
 trv (sizeV (t0 n)) (oddValue (S (height ka)) (E2 ka a v g)).
Definition outputB n a v rho k g :=
 let ka:=S (S n)+2 in
 massO (countT ka) (total ka a v rho k) g+trainMass (sizeV (t0 n)).
Definition oldToken ka a := Z.to_N (tok1 ka (i6K ka a)).
Definition stackOut n a v rho k g l h r :=
 returned0 (depth n) (outputV n a v g) (outputB n a v rho k g)
     l (oldToken (S (S n)+2) a) h r.
Theorem to_stack n a v rho k g l h r mid last dst :
 let ka:=S (S n)+2 in let t:=sizeV (t0 n) in
 let s:=mk6 *> end_train t h r in
 mergeTrace ka a v rho k l g s mid last ->
 PairInvO (S (height ka)) t (E2 ka a v g) (massO (countT ka) (total ka a v rho k) g)
   (waiting ka a l) (endpart h r) dst ->
 slack (depth n) h ->
 (196*p4 (depth n)<=Z.of_nat (residue0 (depth n) (outputV n a v g) h))%Z /\
 dst -[tm]->+ stackOut n a v rho k g l h r.
Proof.
 intros ka t s (_ & _ & _ & _ & _ & U & _) P A.
 destruct (older_sizes n) as (Q & _). fold ka t in Q.
 destruct (scale_room n) as (T & _). fold t in T.
 pose proof (four_pos 0) as Pos.
 pose proof (second_credit (sizeM ka) (countT ka) (margin ka a v) g t T
    ltac:(unfold height in Q;lia) ltac:(lia)) as Y.
 destruct (second_train n _ _ _ _ _ P) as (out & H & W).
 destruct (clear_dv (S (height ka)) t (E2 ka a v g) _ _ _ _ _ ltac:(lia) Y A W) as (G & M).
 destruct (from_zero (depth n) (outputV n a v g) (outputB n a v rho k g)
    l (oldToken ka a) h r G) as (B & D).
 split;[exact B|].
 eapply evstep_progress_trans;[exact H|]. eapply evstep_progress_trans;[exact M|exact D].
Qed.
End lin3e218_return.

Module lin3e218_pair.
Import lin3r_rules lin3t_round lin3b1_jump lin3c3_marker lin3r20_round lin3e190_merge lin3e213_train lin3e212_short lin3e203_ret lin3e36_resK
 lin3e213_pair lin3e210_pair lin3e115_entry lin3e216_gap lin3e215_five lin3e203_parent lin3e201_apply lin3e216_five lin3e217_train lin3e126_foldz
 lin3e218_space lin3e218_limit lin3e218_zero lin3e218_return lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition incoming n a v l g h r :=
 let ka:=S (S n)+2 in
 atNext ka a v (two_more ka a l)
  (end_train (countT ka) g (mk6 *> end_train (sizeV (t0 n)) h r)).
Definition ready_pair n nn a v g h :=
 let ka:=S (S n)+2 in fitsK ka nn /\ a+4<=nn /\ EntryOKb ka a=true /\
 (p4 (S (countT ka))<=Z.of_nat v<=3*p4 (S (countT ka)))%Z /\
 (p4 (countT ka)<=Z.of_nat g<=p4 (height ka))%Z /\ slack (depth n) h.
Lemma counter_lower z V b : (bill z<=credit z V)%Z ->
 16*z<=count0 z V b.
Proof.
 intro A. unfold count0,bill,fee,width0,mdeZ,bias,normal in *.
 cbn [baseF tlen tc length] in *. nia.
Qed.
Definition proceeds n a v rho k g h :=
 let z:=depth n in let V:=outputV n a v g in let b:=outputB n a v rho k g in
 (196*p4 z<=Z.of_nat (residue0 z V h))%Z /\ 16*z<=count0 z V b.
Theorem pair_return n nn a v l g h r :
 ready_pair n nn a v g h ->
 let ka:=S (S n)+2 in
 exists rho k, shortfall ka a v rho k /\ proceeds n a v rho k g h /\
 incoming n a v l g h r -[tm]->+ stackOut n a v rho k g l h r.
Proof.
 intros (F & J & G & B & (Y & Y1) & A) ka. set (t:=sizeV (t0 n)).
 assert (K:3<=ka) by (unfold ka;lia).
 destruct (pair_stop ka nn a v l g (mk6 *> end_train t h r) K F J G B Y)
   as (rho & k & mid & last & H & Q & T & M).
 destruct (scale_room n) as (D & E & _).
 pose proof (two_inputs ka a v rho k l g t h r K G
    (Nat.le_trans 1 10 _ ltac:(lia) D) E Y1 T) as P.
 destruct (to_stack n a v rho k g l h r mid last _ Q P A) as (U & R).
 exists rho,k. split;[exact H|]. split;[|exact (progress_trans _ _ _ _ M R)].
 split;[exact U|]. apply counter_lower.
 pose proof (proj1 (older_sizes n)) as Z.
 destruct Q as (_ & _ & _ & _ & _ & L & _).
 pose proof (four_pos 0).
 apply second_credit;[exact D|unfold height in Z;rewrite Z;lia|fold ka;lia].
Qed.
End lin3e218_pair.

Module lin3e219_value.
Import lin3e116_abs lin3e213_contact lin3e38_lvk lin3e213_train lin3e212_short lin3e213_pair lin3e212_edge lin3e214_end lin3e216_five lin3e218_limit
 lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma wide_train q p I :
 (5<=p /\ p+3<=q)%nat -> p4 q-3*p4 (S p)-5*Z.of_nat q<=I ->
 p4 (p+q) <= 3*trv p I.
Proof.
 intros (P & Q) H. rewrite fourS in H.
 pose proof (compare_p4 (S (S (S p))) q ltac:(lia)) as D.
 rewrite !fourS in D.
 pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as U. rewrite <-p4_eq in U.
 pose proof (four_pos p) as X.
 assert (A:p4 q + 4*p4 p <= 2*I) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) A).
 pose proof (trv_formula p I). pose proof (Z.mul_pos_pos _ _ X X). pose proof (Z.mul_pos_pos _ _ X (four_pos q)). rewrite p4plus. lia.
Qed.
Theorem first_train_floor ka a v rho k :
 (3<=ka)%nat -> shortfall ka a v rho k ->
 p4 (height ka)<=3*trainOut (sizeM ka) (countT ka) (margin ka a v).
Proof.
 intros K (_ & E & _ & G & L & _).
 destruct (ranges ka K) as (_ & P & Q).
 apply wide_train;[lia|].
 pose proof (base_range (sizeM ka)) as H.
 unfold value,margin. rewrite <-E.
 unfold countT,sizeM in *. rewrite p4_eq. lia.
Qed.
Lemma gain t z V g :
 p4 z<=3*V ->
 4*p4 (t+S z)<=credit (t+S z) (trv t (nextV z V g)).
Proof.
 intro H. set (I:=nextV z V g).
 assert (A:2*(I+2)<=7*p4 (S z)).
 { unfold I,nextV,dvValue. rewrite fourS. pose proof (four_pos z). lia. }
 pose proof (four_pos t).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 t) ltac:(lia) A).
 pose proof (trv_formula t I).
 unfold credit. rewrite p4plus. nia.
Qed.
Lemma strong_credit ka a v rho k t g :
 (3<=ka)%nat -> shortfall ka a v rho k ->
 let q:=sizeM ka in let p:=countT ka in
 4*p4 (t+S (height ka))<=credit (t+S (height ka))
   (trv t (oddValue (S (p+q)) (newDebt q p (margin ka a v) g))).
Proof.
 intros K J q p. rewrite reset_value.
 apply gain. exact (first_train_floor _ _ _ _ _ K J).
Qed.
End lin3e219_value.

Module lin3e219_cost.
Import lin3t_round lin3b1_jump lin3r20_round lin3e190_merge lin3e38_lvk lin3e213_train lin3e35_kap lin3e20_zone lin3e212_short lin3e213_pair
 lin3e115_entry lin3e203_parent lin3e201_apply lin3e216_five lin3e9_unit lin3e218_limit lin3e216_room lin3e219_value lin3e218_zero lin3e218_return
 lin3e89_climb lin3e89_tokj lin3e92_inv lin3e83_law lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition freeRun n a v rho k g :=
 count0 (depth n) (outputV n a v g) (outputB n a v rho k g).
Lemma return_lower n a v rho k g :
 shortfall (S (S n)+2) a v rho k ->
 3*p4 (depth n)<=Z.of_nat (freeRun n a v rho k g).
Proof.
 intro S0.
 pose proof (strong_credit (S (S n)+2) a v rho k (sizeV (t0 n)) g ltac:(lia) S0) as T.
 change (4*p4 (depth n)<=credit (depth n) (outputV n a v g)) in T.
 assert (K:(5<=depth n)%nat) by (unfold depth,sizeV;lia).
 pose proof (lin3e38_lvk.p4_lin _ K) as U. rewrite <-p4_eq in U.
 unfold freeRun,count0,bias,normal,width0. cbn [baseF tlen tc length]. lia.
Qed.
Definition cost8 ka a :=
 let P:=PK ka in
 KR P-4*remT ka (i8K ka a) 2+(8*Z.of_N (LpN P)-3*Z.of_nat P-4).
Lemma kr_max ka : (3<=ka)%nat -> KR (PK ka)<=32*p4 (PK ka).
Proof.
 intro H. rewrite (KR_val _ H). unfold KRv. rewrite p2_pow,p4_eq.
 replace (4*pK ka+9) with (2*Z.of_nat (PK ka)+5) by (unfold PK,pK;lia).
 rewrite Z.pow_add_r, Z.pow_mul_r by lia.
 change (2^2) with 4. change (2^5) with 32. unfold pK. lia.
Qed.
Lemma cost_bound ka a : (3<=ka)%nat -> 0<=remT ka (i8K ka a) 2 ->
 cost8 ka a<=44*p4 (PK ka).
Proof.
 intros K R. pose proof (kr_max ka K).
 pose proof (lin3e17_law.LpN_Z (PK ka)) as U.
 rewrite <-p4_eq,fourS in U. unfold cost8. lia.
Qed.
Definition after8 n a v rho k g :=
 Z.to_nat (Z.of_nat (freeRun n a v rho k g)-1-cost8 (S (S n)+2) a).
Lemma room8 n a v rho k g :
 let ka:=(S (S n)+2)%nat in shortfall ka a v rho k ->
 0<=remT ka (i8K ka a) 2 ->
 let m:=freeRun n a v rho k g in let w:=after8 n a v rho k g in
 4096<=Z.of_nat m /\ Z.of_nat m-1=cost8 ka a+Z.of_nat w /\
 2*p4 (depth n)<=Z.of_nat w.
Proof.
 intros ka H R m w. pose proof (return_lower _ _ _ _ _ g H) as U. fold m in U.
 pose proof (cost_bound ka a ltac:(unfold ka;lia) R) as V.
 assert (D:(PK ka+3<=depth n)%nat).
 { unfold depth,height,sizeM,PEof,ka. lia. }
 pose proof (compare_p4 (S (S (S (PK ka)))) (depth n) ltac:(lia)) as C.
 rewrite !fourS in C.
 pose proof (compare_p4 6 (depth n) ltac:(unfold depth,sizeV;lia)) as T.
 change (p4 6) with 4096 in T.
 unfold w,after8. fold ka m. lia.
Qed.
End lin3e219_cost.

Module lin3e219_path.
Import lin3k_phi lin3e201_apply lin3e217_train lin3e218_return lin3e16_res.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition suffix8 n a v g h r :=
 frozen0 (depth n) (residue0 (depth n) (outputV n a v g) h) r.
Local Opaque lin3e137_cnt.cntA lin3e78_old.chk lin3e35_kap.P0K.
Lemma rest_pair L (f:nat->nat*list ps) i m :
 resN L (List.map f (seq i (S (S m)))) =
 resN (resN L (List.map f (seq (S (S i)) m))) [f i;f (S i)].
Proof. cbn [seq List.map]. destruct (f i),(f (S i)). reflexivity. Qed.
Lemma depth_formula n : depth n=21*t0 n+55.
Proof. exact (proj1 (proj2 (older_sizes n))). Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
End lin3e219_path.

Module lin3e220_path.
Import lin3e213_contact lin3e35_kap lin3e36_res lin3e212_short lin3e36_resK lin3e213_pair lin3e212_edge lin3e216_five lin3e218_return
 lin3e220_boundary lin3e220_branches lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem positive_pair ka a v rho n l y r :
 3<=ka -> shortfall ka a v rho n ->
 let p:=countT ka in let d:=margin ka a v in let B:=total ka a v rho n in
 let dst:=hit ka a v rho n l y r in
 PairBoundary (sizeM ka) p d B (waiting ka a l) (endpart y r) dst /\
 (1<=atJ (sizeM ka) d)%N /\
 exists mid last, mergeTrace ka a v rho n l y r mid last.
Proof.
 intros K H p d B dst.
 destruct (early_contact _ _ _ _ _ l y r K H) as (_ & T & D).
 destruct (ranges ka K) as (E & P & Q).
 split;[exact T|]. split;[exact (proj1 (proj1 (select_contact _ _ _ _ _ _ _ T)) D)|].
 assert (L:(p4 (sizeM ka)-3*p4 (S (countT ka))<margin ka a v)%Z).
 { destruct H as (_ & U & _ & G & M & _).
   unfold margin,countT,sizeM. rewrite <-p4_eq in M. lia. }
 rewrite E in T,Q,P,L.
 destruct (partial_pair _ _ _ _ _ _ _ T P Q L D) as (I & m & z & R & I1 & A & Z0).
 rewrite <- E in I,Z0. exists m,z.
 exact (conj I (conj R (conj I1 (conj A Z0)))).
Qed.
Local Opaque lin3e137_cnt.cntA lin3e78_old.chk P0K.
Lemma fit12 : fitsK 5 9.
Proof.
 unfold fitsK. change (i0K 5) with 4. unfold PbK.
 pose proof (PZ 5 ltac:(lia)). pose proof (lZ 5 ltac:(lia)). lia.
Qed.
Lemma deeper n : S (sizeM (S (S n)+2))<=depth n.
Proof. unfold depth,height. lia. Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque depth sizeM PK.
End lin3e220_path.

Module lin3e221_place.
Import lin3e17_val lin3e35_cst lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3e38_lvk lin3e213_train lin3e35_kap lin3e36_res lin3e20_zone
 lin3e212_merge lin3e212_short lin3e36_resK lin3e213_pair lin3e115_entry lin3e203_parent lin3e216_five lin3e216_room lin3e218_return lin3e92_crossz
 lin3e83_law lin3e219_cost lin3e12_place lin3s3_ret lin3e37_lean lin3e92_inv lin3e89_climb lin3e35_size lin3e9_unit lin3e9_inv lin3e220_merge
 lin3e220_choice lin3e221_blocks lin3e221_cross lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition fixedCost ka :=
 KR (PK ka)+(8*Z.of_N (LpN (PK ka))-3*Z.of_nat (PK ka)-4).
Definition expense ka i t := fixedCost ka-4*remT ka i (2+t).
Definition gapAfter ka i t m := Z.to_nat (Z.of_nat m-1-expense ka i t).
Definition sufficient ka m :=
 4096<=Z.of_nat m /\ fixedCost ka+4101<=Z.of_nat m.
Lemma carry_funds ka i j :
 (3<=ka)%nat -> 0<=remT ka i j -> sufficient ka (countM ka i j).
Proof.
 intros K T. pose proof (hb2_K ka K) as H.
 change (KKv ka + Z.max 0 (UKKv ka) + 4200 <= OGK ka) in H.
 pose proof (OG_K ka K) as L.
 assert (Y:UKKv ka=8*Z.of_N (LpN (PK ka))-3*Z.of_nat (PK ka)-4)
    by (rewrite (UoP_K ka K),(KdP_K ka K);lia).
 assert (A:0<=(128*4^Z.of_nat (PK ka)+1)*remT ka i j).
 { apply Z.mul_nonneg_nonneg;[pose proof (four_pos (PK ka)) as U;rewrite p4_eq in U;lia|exact T]. }
 assert (B:4100<=OGK ka).
 { pose proof (PZ ka K). pose proof (lZ ka K).
   pose proof (lin3e38_lvk.p4_lin (PK ka) ltac:(unfold PK;lia)).
   assert (C:100<=4^Z.of_nat (PK ka)) by (unfold PK in *;lia). clear - L C. nia. }
 unfold sufficient,countM,gainM,fixedCost. lia.
Qed.
Lemma train_funds n m :
 let ka:=(S (S n)+2)%nat in
 3*p4 (depth n)<=Z.of_nat m -> sufficient ka m.
Proof.
 intros ka M. pose proof (kr_max ka ltac:(unfold ka;lia)).
 pose proof (lin3e17_law.LpN_Z (PK ka)) as U.
 rewrite <-p4_eq,fourS in U.
 pose proof (compare_p4 (S (S (S (PK ka)))) (depth n)
   ltac:(unfold depth,height,sizeM,PEof,ka;lia)) as C.
 rewrite !fourS in C.
 pose proof (compare_p4 6 (depth n) ltac:(unfold depth,sizeV;lia)) as T.
 change (p4 6) with 4096 in T.
 unfold sufficient,fixedCost. lia.
Qed.
Lemma can_place ka i t m :
 sufficient ka m -> 0<=remT ka i (2+t) ->
 let w:=gapAfter ka i t m in
 (4100<=w)%nat /\ Z.of_nat m-1=expense ka i t+Z.of_nat w.
Proof. unfold sufficient,gapAfter,expense. intros. cbv zeta. lia. Qed.
Local Open Scope nat_scope.
Inductive Phase := Returned (m:nat) | Placed (w:nat).
Definition validPhase ka phase :=
 match phase with Returned m=>sufficient ka m | Placed w=>4100<=w end.
Definition walking ka b t phase l r :=
 let Xs:=blocks ka (i4K ka b) t in
 match phase with
 | Returned m=>walkS l Xs (N.of_nat (5+m)) r
 | Placed w=>walkS l Xs (N.of_nat (6*Lp (PK ka)+2)) (trainS (PK ka) (N.of_nat w) r)
 end.
Definition pairState ka b t phase l r c :=
 token_floor ka (i4K ka b) t /\ validPhase ka phase /\ c=walking ka b t phase l r.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e9_inv.mZ lin3e38_lvl.PL.
Theorem placement ka nn b t m l r c :
 3<=ka -> fitsK ka nn -> b+4<=nn -> enables ka (i6K ka b) t ->
 pairState ka b t (Returned m) (two_more ka b l) r c ->
 let i:=i6K ka b in let w:=gapAfter ka i t m in
 (Z.of_nat m-1=expense ka i t+Z.of_nat w)%Z /\
 exists c', c -[tm]->+ c' /\ pairState ka (b+2) (S t) (Placed w) l r c'.
Proof.
 intros K F J E (A & M & ->) i w. change (sufficient ka m) in M.
 destruct (cross_all ka nn b t l r (N.of_nat (m+3)) K F J A E
   ltac:(unfold sufficient in M;lia)) as (Y & S1 & U & D & P).
 fold i in Y,U,D,P,S1. destruct (can_place _ _ _ _ M Y) as (W & V). fold w in W,V.
 set (p:=PK ka) in *. set (z:=remT ka i (2+t)) in *.
 set (s:=exS p (Z.to_N z)) in *. set (k:=exN p (Z.to_N z)) in *.
 assert (Pl:placeB p s (N.of_nat (m+3)-4)=Some (N.of_nat w)).
 { apply (placeB_K ka);[exact K|exact S1|]. unfold expense,fixedCost in V.
   fold p z in V. fold p. unfold sufficient in M. clear - D V M. lia. }
 pose proof (e12_placeB p s k _ _ (ls l (btoks (blocks ka i t))) r
    ltac:(unfold p,PK;(clear; lia)) Pl) as R.
 rewrite dts_train in R by (unfold p,PK;lia).
 assert (L:Z.of_N (6+3*s+k)=tokJ ka i (2+t)).
 { destruct E as (H & _). fold i in H.
   pose proof (tok_div3 ka K i (2+t) ltac:(clear;lia) ltac:(unfold expOK,valOK in *;(clear - H i;lia))) as T.
   fold z p in T. clear - U T. lia. }
 replace (N.of_nat (m+3)+2)%N with (N.of_nat (5+m)) in P by (clear; lia).
 split;[exact V|]. exists (walking ka (b+2) (S t) (Placed w) l r).
 split;[|exact (conj (floor_out _ _ _ _ K F J E) (conj W eq_refl))].
 eapply progress_trans;[exact P|].
 unfold walking. change (i4K ka (b+2)) with i. rewrite more_block.
 unfold walkS,trainS. fold p. rewrite Nat2N.id. cbn [btoks flat_map]. rewrite ls_app3.
 replace (N.to_nat (Z.to_N (tokJ ka i (2+t)))) with (6+3*N.to_nat s+N.to_nat k)
    by (clear - L;lia). exact R.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e9_inv.mZ lin3e38_lvl.PL.
End lin3e221_place.

Module lin3e221_full.
Import lin3r_rules lin3k_phi lin3b1_jump lin3e213_contact lin3e38_lvk lin3e213_train lin3e35_kap lin3e36_res lin3e20_zone lin3e212_merge
 lin3e212_short lin3e36_resK lin3e213_pair lin3e115_entry lin3e216_room lin3e214_ceiling lin3e104_cst lin3e92_inv lin3e35_size lin3e220_merge
 lin3e220_branches lin3m2_ahalf lin3e220_choice lin3e221_blocks lin3e221_cross lin3e221_place lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition mergeOK ka i t :=
 enables ka i t /\ valOKh ka i (2+t) /\ bandR ka i (2+t)=true.
Definition overOK ka i t w :=
 (signedM ka i (2+t) w+Z.of_nat (cOv (sizeM ka))<=0)%Z.
Definition frozenM ka i t w r :=
 WOv (sizeM ka) *> [S0]^^(residueM ka i (2+t) w) *> r.
Lemma less_floor ka i t : token_floor ka i (S t) -> token_floor ka i t.
Proof. intros (A & B). split;[exact A|]. intros j J. apply B. lia. Qed.
Theorem complete_merge ka nn b t w l r c :
 3<=ka -> fitsK ka nn -> b+4<=nn ->
 mergeOK ka (i6K ka b) t -> overOK ka (i6K ka b) t w ->
 pairState ka b t (Placed w) (two_more ka b l) r c ->
 let i:=i6K ka b in let j:=2+t in let d:=signedM ka i j w in
 atJ (sizeM ka) d=0%N /\
 Z.of_nat (residueM ka i j w)=(-d-Z.of_nat (cOv (sizeM ka)))%Z /\
 exists c', c -[tm]->+ c' /\ pairState ka (b+2) t (Returned (countM ka i j))
    l (frozenM ka i t w r) c'.
Proof.
 intros K F J (E & V & H) O (A & W & ->) i j d.
 change (4100<=w) in W. unfold overOK in O. fold i j d in O.
 pose proof (hl_K ka K) as L.
 destruct (cross_all ka nn b t l (trainS (PK ka) (N.of_nat w) r)
    (6*LpN (PK ka)) K F J A E ltac:(clear - L;lia)) as (Y & S1 & U & D & P).
 replace (6*LpN (PK ka)+2)%N with (N.of_nat (6*Lp (PK ka)+2)) in P
   by (rewrite LpN_eq;(clear;lia)).
 fold i j in Y,S1,U,D,P.
 destruct (regular_merge ka i j l (blocks ka i t) w r _ _ K ltac:(unfold j;lia)
   V H W Y S1 U D) as (rho & m & M & R).
 destruct (choose_merge ka i j rho m w l (blocks ka i t) 0 r M ltac:(lia))
   as (Q & _ & _ & Z0 & T).
 destruct (T O) as (B & X).
 split;[apply Z0;unfold d,signedM in O;lia|]. split;[exact B|].
 exists (walking ka (b+2) t (Returned (countM ka i j)) l (frozenM ka i t w r)).
 split.
 - exact (progress_trans _ _ _ _ P (progress_trans _ _ _ _ R (evstep_progress_trans _ _ _ _ Q X))).
 - exact (conj (less_floor _ _ _ (floor_out _ _ _ _ K F J E))
      (conj (carry_funds ka i j K Y) eq_refl)).
Qed.
Lemma ample_guard ka i t w z :
 3<=ka -> mergeOK ka i t -> S (sizeM ka)<=z ->
 (2*p4 z<=Z.of_nat w)%Z ->
 overOK ka i t w /\ (p4 z<=Z.of_nat (residueM ka i (2+t) w))%Z.
Proof.
 intros K (_ & _ & H) Q W. unfold bandR in H. apply Z.leb_le in H.
 pose proof (PZ ka K). pose proof (lZ ka K).
 pose proof (ceiling (PK ka) (szPL ka 0 K) (remT ka i (2+t))
   ltac:(unfold PK;(clear - H0 H1;lia)) ltac:(clear - H;lia)) as M.
 change (2*billM ka i (2+t)<3*4^Z.of_nat (sizeM ka))%Z in M.
 rewrite <-p4_eq in M.
 pose proof (compare_p4 _ _ Q) as Y. rewrite fourS in Y.
 assert (N:5<=sizeM ka) by (unfold sizeM,PEof,PK;lia). pose proof (lin3e38_lvk.p4_lin _ N) as U.
 rewrite <-p4_eq in U. pose proof (proj1 (cOv_spec (sizeM ka))).
 unfold overOK,residueM,remain,signedM. lia.
Qed.
End lin3e221_full.

Module lin3e221_partial.
Import lin3r_rules lin3b1_jump lin3r13_psi lin3c3_marker lin3r19_jump lin3e190_merge lin3e213_train lin3e35_kap lin3e20_zone lin3e212_merge
 lin3e212_short lin3e203_ret lin3e36_resK lin3e213_pair lin3e212_edge lin3e115_entry lin3e212_place lin3e214_end lin3e214_five lin3e215_cut
 lin3e216_gap lin3e203_parent lin3e201_apply lin3e216_five lin3e218_pair lin3e218_zero lin3e218_return lin3e89_pop lin3e83_law lin3e219_cost
 lin3e115_e2 lin3e92_inv lin3e219_path lin3e35_wok lin3e220_merge lin3e220_branches lin3e220_path lin3e221_blocks lin3e221_place lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition massStart ka a v :=
 Z.to_nat (gainM ka (i6K ka a) 2-3-psi (family ka) 0-margin ka a v).
Definition returnCount n a v g :=
 let ka:=S (S n)+2 in
 count0 (depth n) (outputV n a v g)
  (massO (countT ka) (massStart ka a v) g+trainMass (sizeV (t0 n))).
Definition rearTrains n g h r :=
 mk6 *> end_train (countT (S (S n)+2)) g (mk6 *> end_train (sizeV (t0 n)) h r).
Lemma mass_exact ka a v rho k :
 shortfall ka a v rho k -> total ka a v rho k=massStart ka a v.
Proof.
 intros (J & D & G & _).
 assert (H:(rho<=maxSN (family ka))%N)
    by (change (rho<=LpN (PEof (PK ka))-1)%N;lia).
 pose proof (used_psi (family ka) rho rho (or_introl eq_refl) H (N.le_refl _)) as X.
 rewrite N.sub_diag in X.
 change (Z.of_N (usedFN (family ka) rho rho)=
   lin3e212_merge.debit (PK ka) (remT ka (i6K ka a) 2)) in D.
 change (3*Z.of_N rho+Z.of_N k+3=gainM ka (i6K ka a) 2)%Z in G.
 unfold total,mass,massStart,margin. unfold psi in X |- *. lia.
Qed.
Lemma return_exact n a v rho k g :
 shortfall (S (S n)+2) a v rho k ->
 freeRun n a v rho k g=returnCount n a v g.
Proof.
 intro H. unfold freeRun,outputB,returnCount.
 rewrite (mass_exact _ _ _ _ _ H). reflexivity.
Qed.
Theorem short_start ka nn a v l R :
 3<=ka -> fitsK ka nn -> a+4<=nn -> EntryOKb ka a=true ->
 (p4 (S (countT ka))<=Z.of_nat v<=3*p4 (S (countT ka)))%Z ->
 exists rho n, shortfall ka a v rho n /\
 unitA ka a v (two_more ka a l) R -[tm]->+
 merged ka a l (N.of_nat (tailgap ka a v)) (mk6 *> R) rho n.
Proof.
 intros K F A B V.
 destruct (place ka nn a v K F ltac:(lia) B V) as (T & _).
 destruct (tests ka a K B) as (G & D & C & W & M).
 set (X:=Z.to_N (tok1 ka (i4K ka a))).
 set (g:=Z.to_nat (tok1 ka (i4K ka a)-2-roomK ka (a+2))).
 pose proof (tok1_ge ka nn K F a ltac:(lia)) as HX. unfold i4K in X,G,g.
 destruct (reach_merge ka nn K F a l X (mk6 *> R) g (N.of_nat (tailgap ka a v))
  (hK ka) _ A ltac:(unfold X;(clear - HX;lia)) ltac:(unfold X;(clear - HX;lia))
  ltac:(unfold g,X;(clear - G HX;lia)) D C W ltac:(clear - T;lia) eq_refl M) as (rho & n & I & U & E & O & P).
 exists rho,n. split;[|exact P].
 unfold shortfall. cbv zeta. split;[exact I|]. split;[exact E|]. split;[exact O|].
 pose proof (scales ka K). unfold countT in V. unfold avail. lia.
Qed.
Theorem partial_merge n nn a v l g h r c :
 let ka:=S (S n)+2 in
 ready_pair n nn a v g h ->
 pairState ka a 0 (Placed (tailgap ka a v)) (two_more ka a l) (rearTrains n g h r) c ->
 (0<margin ka a v)%Z /\ (3*p4 (depth n)<=Z.of_nat (returnCount n a v g))%Z /\
 (196*p4 (depth n)<=Z.of_nat (residue0 (depth n) (outputV n a v g) h))%Z /\
 exists c', c -[tm]->+ c' /\
 pairState ka (a+2) 0 (Returned (returnCount n a v g)) l (suffix8 n a v g h r) c'.
Proof.
 intros ka (F & J & G & B & (Y & Y1) & A) (_ & _ & ->).
 set (t:=sizeV (t0 n)). set (R:=mk6 *> end_train t h r).
 assert (K:3<=ka) by (unfold ka;lia).
 destruct (short_start ka nn a v l (end_train (countT ka) g R) K F J G B)
   as (rho & k & H & M).
 destruct (positive_pair ka a v rho k l g R K H) as (_ & _ & mid & last & T).
 pose proof T as (_ & X & _ & X1 & L).
 destruct (early_contact _ _ _ _ _ l g R K H) as (U & _ & D).
 destruct (dv_stop _ _ _ _ _ _ _ _ (train_sizes ka K) (high ka a v K G) Y L)
   as (Z0 & P).
 destruct (scale_room n) as (D1 & E & _).
 pose proof (two_inputs ka a v rho k l g t h r K G
    (Nat.le_trans 1 10 _ ltac:(lia) D1) E Y1 Z0) as I.
 destruct (to_stack n a v rho k g l h r mid last _ T I A) as (W & S1).
 pose proof (return_lower n a v rho k g H) as C.
 rewrite (return_exact _ _ _ _ _ g H) in C.
 split;[exact D|]. split;[exact C|]. split;[exact W|].
 exists (stackOut n a v rho k g l h r). split.
 - eapply progress_trans;[exact M|].
   eapply evstep_progress_trans;[exact U|].
   eapply evstep_progress_trans;[exact X|].
   eapply evstep_progress_trans;[exact X1|].
   eapply evstep_progress_trans;[exact P|exact S1].
 - destruct (tests _ _ K G) as (_ & V & Cap & _).
   split;[split;[exact (proj1 (floor_out ka nn a 0 K F J (conj V Cap)))|intros j B0;lia]|].
   split;[exact (train_funds n _ C)|].
   rewrite <- (return_exact _ _ _ _ _ g H). reflexivity.
Qed.
End lin3e221_partial.
