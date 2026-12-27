(* 10 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c1_to_z09_cross d0_to_e12_ret d40_to_r20_jumpc e12_to_e40_clsx e17_to_f74_low e184_to_e227_upper e229_to_e549_four
 e232_to_e493_land e270_to_e593_tail e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk e35_to_e36_word e38_to_e579_speed e38_to_e772_index e39_to_e523_paid
 e39_to_w08_pow e40_to_e108_tow.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e313_index.
Import lin3e9_unit lin3e41_tow lin3e38_up lin3e34_tr lin3e257_gate lin3e8_arith lin3e27_geo.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition admissible d r n :=
 (muL (dlam d)^Z.of_nat n*vL (dlam d) (dkap d) r <=?
  dlam d^Z.of_nat n*vL (dlam d) (dkap d) (dM d)).
Fixpoint first_bad d r n :=
 match n with
 | O => O
 | S k => if admissible d r k then S k else first_bad d r k
 end.
Lemma cut_at d r n :
 2<=dlam d -> 0<=vL (dlam d) (dkap d) r -> ~roomR d r n ->
 let j:=first_bad d r n in
 (j<=n)%nat /\ forall i, (i<j)%nat <-> roomR d r i.
Proof.
 intros L V. induction n as [|n IH];intros N j.
 - split;[exact (le_n _)|]. intro i. split;[unfold j;cbn;lia|].
   intro H. exfalso. apply N. exact (capS_anti _ _ _ _ i O L (conj V (Z.le_refl _)) (Nat.le_0_l _) H).
 - unfold j. cbn [first_bad]. destruct (admissible d r n) eqn:A; unfold admissible in A; [apply Z.leb_le in A|apply Z.leb_gt in A].
   + split;[exact (le_n _)|]. intro i. split.
     * intro H. exact (capS_anti _ _ _ _ n i L (conj V (Z.le_refl _)) ltac:(lia) A).
     * intro H. destruct (le_dec (S n) i) as [B|B];[|lia]. exfalso.
       apply N. exact (capS_anti _ _ _ _ i (S n) L (conj V (Z.le_refl _)) B H).
   + destruct (IH (fun H=>Z.lt_irrefl _ (Z.lt_le_trans _ _ _ A H))) as [B C]. exact (conj (le_S _ _ B) C).
Qed.
Definition crossing d r st j :=
 let rs:=rsOf st in let xs:=newLv (KR (dP d)) r rs in
 (j<=length rs)%nat /\ dM d<nth j xs 0 /\
 forall i,(i<=length rs)%nat -> (nth i xs 0<=dM d <-> (i<j)%nat).
Theorem first_crossing d st r :
 LvD d -> InvLd d st -> Firstd d r (rsOf st) ->
 dM d<outR d r (length (rsOf st)) ->
 crossing d r st (first_bad d r (length (rsOf st))).
Proof.
 intros D A F N. pose proof (proj1 (proj2 D)) as L.
 pose proof (proj1 (proj2 (proj2 (proj1 A)))) as G.
 change (GeoL (dlam d) (dkap d) (rsOf st)) in G.
 assert (B:match rsOf st with []=>True|x::_=>
     vL (dlam d) (dkap d) r=dlam d*vL (dlam d) (dkap d) x end).
 { pose proof (proj2 (proj2 F)) as H. destruct (rsOf st);[exact I|apply (vL_aff _ L);exact H]. }
 assert (V:0<=vL (dlam d) (dkap d) r).
 { pose proof (proj2 (proj2 (proj2 (proj1 A)))) as Y.
   pose proof (proj2 (proj2 F)) as H. change (Forall (fun a=>0<=vL (dlam d) (dkap d) a) (rsOf st)) in Y. destruct (rsOf st);[exact H|]. rewrite B. apply Z.mul_nonneg_nonneg;[lia|].
   exact (Forall_inv Y). }
 destruct (cut_at d r _ L V (fun H=>Z.lt_irrefl _ (Z.lt_le_trans _ _ _ N
    (proj1 (scalar_room d st r D A F) H)))) as [J Cut].
 pose proof (proj1 (geoL_next _ _ (KR (dP d)) _ r G B)) as T.
 unfold crossing,newLv.
 assert (E:length (trR (KR (dP d)) r (map (gOut (KR (dP d))) (rsOf st)))=S (length (rsOf st)))
   by (rewrite trR_length,map_length;reflexivity).
 assert (U:exists xs, trR (KR (dP d)) r (map (gOut (KR (dP d))) (rsOf st))=r::xs).
 { destruct (map _ _);eexists;reflexivity. }
 destruct U as [xs X]. rewrite X in T,E |- *. injection E as E.
 split;[exact J|].
 assert (P:forall i,(i<=length (rsOf st))%nat ->
    (nth i (r::xs) 0<=dM d <-> (i<first_bad d r (length (rsOf st)))%nat)).
 { intros i I0. rewrite Cut. exact (capL_exact _ L _ _ _ _ i T ltac:(lia)). }
 split;[|exact P]. apply Z.nle_gt. rewrite P by exact J. exact (Nat.lt_irrefl _).
Qed.
End lin3e313_index.

Module lin3e315_prefix.
Import lin3e9_unit lin3e41_tow lin3e38_up lin3e34_tr lin3e257_gate lin3e40_lvg lin3e27_geo lin3e11_inv lin3e15_cross lin3e27_inv.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma retained_first d r st i :
 LvD d -> InvLd d st -> Firstd d r (rsOf st) ->
 Firstd d r (firstn i (rsOf st)).
Proof.
 intros D A [R [H B]]. split;[exact R|]. split;[exact H|].
 pose proof (proj2 (proj2 (proj2 (proj1 A)))) as Y.
 change (Forall (fun a=>0<=vL (dlam d) (dkap d) a) (rsOf st)) in Y.
 destruct (rsOf st) as [|a t];[destruct i;exact B|].
 destruct i;[|exact B].
 pose proof (proj1 (proj2 D)) as L. apply (vL_aff _ L) in B.
 cbn [firstn]. rewrite B. apply Z.mul_nonneg_nonneg;[lia|exact (Forall_inv Y)].
Qed.
Lemma first_more (rs:list Z) i : (i<length rs)%nat ->
 firstn (S i) rs = firstn i rs ++ [nth i rs 0].
Proof.
 revert rs. induction i;intros [|x rs] H;try solve [cbn in H;lia].
 - reflexivity.
 - cbn [firstn nth app]. f_equal. apply IHi. cbn in H. lia.
Qed.
Definition prefix_gaps d st j := gapsOf (dP d) (firstn j (rsOf st)).
Theorem valid_prefix d st r j :
 LvD d -> InvLd d st -> Firstd d r (rsOf st) ->
 (j<=length (rsOf st))%nat -> (forall i,(i<j)%nat -> roomR d r i) ->
 CrossG [dcl d] (dP d) r (prefix_gaps d st j).
Proof.
 intros D A R J C. destruct j as [|i];[exact I|].
 pose proof (proj1 A) as T.
 pose proof (TrGL_firstn _ _ _ _ _ _ (rsOf st) i T) as V.
 pose proof (retained_first d r st i D A R) as F.
 assert (Cap:capS (dlam d) (dkap d) (dM d) r (firstn i (rsOf st))).
 { unfold capS. rewrite firstn_length,Nat.min_l by lia. exact (C i (Nat.lt_succ_diag_r _)). }
 pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 D)))))) as Gap.
 set (y:=nth i (rsOf st) 0).
 assert (H:dlo d<=y<=dM d).
 { apply (proj1 (Forall_forall _ _) (proj1 (proj2 T))). exact (nth_In _ _ J). }
 pose proof (Gap y H) as G.
 unfold prefix_gaps. rewrite first_more by exact J. unfold gapsOf. rewrite map_app.
 exact (proj1 (crossG_core _ _ _ _ _ _ _ _ _ _ _ D _ r
   (Z.to_N (KR (dP d)+4-3*y)) V F Cap ltac:(clear -G;lia))).
Qed.
End lin3e315_prefix.

Module lin3e315_cut.
Import lin3e9_unit lin3e41_tow lin3e38_up lin3e34_tr lin3e257_exit lin3e257_gate lin3e9_inv lin3e313_index lin3e15_cross lin3e8_arith lin3e27_inv
 lin3e315_prefix.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition trim st j : lst :=
 let '(rs,G,a,b):=st in (firstn j rs,G,a,b).
Lemma trim_inv d st j :
 InvLd d st -> InvLd d (trim st j).
Proof.
 destruct st as [[[rs G] a] b]. intros [T U]. split.
 - exact (TrGL_firstn _ _ _ _ _ _ rs j T).
 - exact U.
Qed.
Theorem prefix_exit d st r j :
 LvD d -> InvLd d st -> Firstd d r (rsOf st) -> (j<=length (rsOf st))%nat ->
 rAt (KR (dP d)) r (map gz (prefix_gaps d st j))=outR d r j /\
 (roomR d r j <-> outR d r j<=dM d).
Proof.
 intros D A F B.
 assert (C:rsOf (trim st j)=firstn j (rsOf st)) by (destruct st as [[[rs G] a] b];reflexivity).
 pose proof (retained_first d r st j D A F) as R.
 rewrite <-C in R.
 pose proof (trim_inv _ _ j A) as T.
 pose proof (scalar_exit _ _ _ D T R) as X.
 pose proof (scalar_room _ _ _ D T R) as Y.
 assert (J:length (rsOf (trim st j))=j) by (rewrite C,firstn_length,Nat.min_l;lia).
 rewrite J in X,Y. split;[|exact Y].
 unfold newLv in X. rewrite trR_last in X.
 pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 D)))))) as Gap.
 unfold prefix_gaps. rewrite <-C.
 rewrite (gzL_gapsOf (dP d) (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d) Gap (rsOf (trim st j)) (proj1 (proj2 (proj1 T)))). exact X.
Qed.
Definition fault d r st j :=
 (j<=length (rsOf st))%nat /\ dM d<outR d r j /\
 forall i,(i<j)%nat -> outR d r i<=dM d.
Theorem cut_row d st r :
 let j:=first_bad d r (length (rsOf st)) in
 LvD d -> InvLd d st -> Firstd d r (rsOf st) -> dM d<outR d r (length (rsOf st)) ->
 fault d r st j /\ CrossG [dcl d] (dP d) r (prefix_gaps d st j).
Proof.
 intros j D A F N.
 pose proof (proj2 (proj2 (retained_first d r st 0 D A F))) as V.
 pose proof (proj1 (proj2 D)) as L.
 destruct (cut_at d r _ L V (fun H=>Z.lt_irrefl _ (Z.lt_le_trans _ _ _ N
    (proj1 (scalar_room d st r D A F) H)))) as [J Cut].
 fold j in J,Cut. split;[|exact (valid_prefix _ _ _ _ D A F J (fun i B=>proj1 (Cut i) B))].
 split;[exact J|]. split.
 - apply Z.nle_gt. intro Y. exact (Nat.lt_irrefl j
     (proj2 (Cut j) (proj2 (proj2 (prefix_exit d st r j D A F J)) Y))).
 - intros i H. exact (proj1 (proj2 (prefix_exit d st r i D A F ltac:(lia))) (proj1 (Cut i) H)).
Qed.
End lin3e315_cut.

Module lin3e316_wide.
Import lin3e41_tow lin3e41_fin lin3e38_lvl lin3e9_unit lin3e15_ucls lin3e15_cross lin3e40_lvg lin3e38_sz lin3e38_lvk lin3e40_reg lin3e40_l3 lin3e40_w3.
Local Open Scope Z_scope.
Definition wide d :=
 RegSz (dP d) /\ dlo d=Z.of_N (RloG (dcl d) (dP d)) /\
 0<=uD (dcl d)<=1000 /\
 WokG (AP (dP d)) (dcl d) (dP d) (dh d) (dc d)=true.
Lemma wide_middle ka a b c : (3<=ka)%nat -> wide (d3K ka a b c).
Proof.
 intro K. split;[exact (regPL ka 2 K)|]. split;[reflexivity|].
 exact (conj uD_cz3 (wokG3_K ka K)).
Qed.
Lemma wide_bounds P :
 RegSz P ->
 4^Z.of_nat P<=AP P /\
 AP P+1000<2*4^Z.of_nat (S P) /\
 4100<=KR P+4-3*AP P.
Proof.
 intro R. pose proof (proj1 R) as H. pose proof (L_A P R).
 pose proof (lin3e38_sz.A_big P R). pose proof (lin3e38_lvk.p4_lin P ltac:(lia)).
 rewrite (KR_R P R),(AP_R P R),Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Theorem wide_properties d :
 LvD d -> wide d ->
 let P:=dP d in
 dM d<=AP P /\
 LandOb (dcl d) P (dh d) (dc d) (dlo d) (AP P) /\
 (forall r,dlo d<=r<=AP P -> 4100<=KR P+4-3*r).
Proof.
 intros L (R & Low & U & W) P.
 destruct L as (_ & _ & Cl & LO & _ & _ & _ & _ & _ & A & B & _).
 destruct (wide_bounds P R) as (Y & Z0 & F).
 pose proof (uOK_ub _ (proj1 Cl)) as E. fold P in A,B.
 split;[lia|]. split;[|intros;lia].
 apply LandOb_W;[exact W|exact LO|].
 intros r [H T]. rewrite Low in H. fold P in H. split;[exact H|].
 unfold RloG in H. lia.
Qed.
End lin3e316_wide.

Module lin3e316_cross.
Import lin3e41_tow lin3e38_up lin3e8_arith lin3e9_unit lin3e9_inv lin3e15_cross lin3e27_geo lin3e27_inv lin3e40_lvg lin3e257_gate lin3e315_prefix
 lin3e315_cut lin3e316_wide.
Local Open Scope Z_scope.
Definition fits_before d r j M :=
 let i:=Nat.pred j in
 muL (dlam d)^Z.of_nat i*vL (dlam d) (dkap d) r <=
 dlam d^Z.of_nat i*vL (dlam d) (dkap d) M.
Definition extends_to d r j := j=O \/ fits_before d r j (AP (dP d)).
Definition written d r st j :=
 removelast (trR (KR (dP d)) r (map gz (prefix_gaps d st j))).
Definition valid_writes d rs :=
 TrGL (dh d) (dc d) (dlam d) (dkap d) (dlo d) (AP (dP d)) rs.
Lemma wide_step d :
 LvD d -> LandOb (dcl d) (dP d) (dh d) (dc d) (dlo d) (AP (dP d)) ->
 forall r G t, r mod mZ (dh d)=dc d -> dlo d<=r<=AP (dP d) -> (4096<=G)%N ->
 CrossG [dcl d] (dP d) (gz G+4*r-KR (dP d)) t -> CrossG [dcl d] (dP d) r (G::t).
Proof.
 intros (_ & _ & _ & L & _) Land r G t R B H C.
 split;[lia|]. split;[exists (dcl d);split;[left;reflexivity|exact (Land r R B)]|exact (conj H C)].
Qed.
Theorem wide_prefix d st r j :
 LvD d -> wide d -> InvLd d st -> Firstd d r (rsOf st) ->
 (j<=length (rsOf st))%nat -> extends_to d r j ->
 CrossG [dcl d] (dP d) r (prefix_gaps d st j) /\
 valid_writes d (written d r st j) /\ length (written d r st j)=j /\
 outR d r j mod mZ (dh d)=dc d.
Proof.
 intros L W A F J [->|Fit].
 - split;[exact I|]. split;[apply TrGL_nil|]. split;[reflexivity|].
   rewrite <- (proj1 (prefix_exit d st r O L A F J)). exact (proj1 F).
 - destruct (wide_properties d L W) as [M [Land Gap]].
   pose proof (retained_first d r st j L A F) as [Res [Low Base]].
   destruct (TrGL_firstn _ _ _ _ _ _ (rsOf st) j (proj1 A)) as (C & B & G & V).
   assert (T:valid_writes d (firstn j (rsOf st))).
   { refine (conj C (conj _ (conj G V))). eapply Forall_impl;[|exact B].
     intros x X. cbv beta in X. lia. }
   assert (Len:length (firstn j (rsOf st))=j) by (rewrite firstn_length;lia).
   unfold fits_before in Fit. rewrite <-Len in Fit.
   destruct (e27_trail_next (dP d) (dh d) (dc d) (dlam d) (dkap d) (dlo d)
     (AP (dP d)) (proj1 (proj2 L)) (CrossG [dcl d] (dP d)) (fun _=>I)
     (wide_step d L Land) Gap _ r T Res Base Low Fit) as (U & X & E & _ & Mod & _).
   rewrite Len in E. rewrite <- (proj1 (prefix_exit d st r j L A F J)).
   exact (conj U (conj X (conj E Mod))).
Qed.
End lin3e316_cross.

Module lin3e318_ratio.
Import lin3e41_tow lin3e9_unit lin3e27_geo lin3e38_sz lin3e38_lvk lin3e257_gate lin3e257_exit lin3e227_upper.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition cap d r j M :=
 muL (dlam d)^Z.of_nat j*vL (dlam d) (dkap d) r <=
 dlam d^Z.of_nat j*vL (dlam d) (dkap d) M.
Lemma under d r j M :
 2<=dlam d -> cap d r j M -> outR d r j<=M.
Proof.
 intros L B. unfold outR,exitR.
 set (l:=dlam d) in *. set (k:=dkap d) in *.
 assert (H:0<l^Z.of_nat j) by (apply Z.pow_pos_nonneg;lia).
 unfold cap in B. fold l k in B.
 apply Z.div_le_upper_bound;[lia|].
 pose proof (Z.div_le_upper_bound _ _ _ H B) as V. unfold vL in V |- *. nia.
Qed.
Lemma over_bound d r j M :
 2<=dlam d ->
 dlam d^Z.of_nat j*vL (dlam d) (dkap d) M <=
 muL (dlam d)^Z.of_nat j*vL (dlam d) (dkap d) r ->
 M<=outR d r j.
Proof.
 intros L B. unfold outR,exitR.
 set (l:=dlam d) in *. set (k:=dkap d) in *.
 assert (H:0<l^Z.of_nat j) by (apply Z.pow_pos_nonneg;lia).
 apply Z.div_le_lower_bound;[lia|].
 pose proof (Z.div_le_lower_bound _ _ _ H B) as V. unfold vL in V |- *. nia.
Qed.
Lemma toll_ratio P :
 RegSz P ->
 let M:=(4^Z.of_nat P-(12*Z.of_nat P+16))/4 in
 0<=M /\ M<=AP P /\ AP P<tollL P /\ tollL P<=50*M.
Proof.
 intros R M. pose proof (proj1 R) as H.
 pose proof (lin3e38_lvk.p4_lin P ltac:(lia)).
 pose proof (L_A P R). unfold M,tollL. rewrite (AP_R P R),(UK_R P R). lia.
Qed.
Lemma cube_ratio l : 16<=l -> 50*l^3<=muL l^3.
Proof.
 intro L. assert (T:15*l<=4*muL l) by (unfold muL;lia).
 assert (H:(15*l)^3<=(4*muL l)^3) by (apply Z.pow_le_mono_l;lia).
 rewrite !Z.pow_mul_l in H.
 assert (0<=l^3) by (apply Z.pow_nonneg;lia). lia.
Qed.
End lin3e318_ratio.

Module lin3e318_probe.
Import lin3e41_tow lin3e9_unit lin3e27_geo lin3e313_index lin3e318_ratio.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition pass d r i :=
 (muL (dlam d)^Z.of_nat i*vL (dlam d) (dkap d) r <=?
  dlam d^Z.of_nat i*vL (dlam d) (dkap d) (AP (dP d))).
Definition safe d r i := cap d r i (AP (dP d)).
Fixpoint probe fuel d r n i :=
 match fuel with
 | O=>i
 | S a=>if (Nat.ltb i n && pass d r i)%bool then probe a d r n (S i) else i
 end.
Definition choice d r n := probe 3 d r n (first_bad d r n).
Theorem probe_spec a d r n i :
 let j:=probe a d r n i in
 (i<=n)%nat -> (forall k,(k<i)%nat -> safe d r k) ->
 ~safe d r (i+a) ->
 (i<=j<=i+a)%nat /\ (j<=n)%nat /\
 (forall k,(k<j)%nat -> safe d r k) /\ (j=n \/ ~safe d r j).
Proof.
 revert i. induction a as [|a IH];intros i j I0 A B;unfold j;cbn [probe].
 - rewrite Nat.add_0_r in B. exact (conj (conj (le_n _) (Nat.le_add_r _ _)) (conj I0 (conj A (or_intror B)))).
 - destruct (Nat.ltb i n && pass d r i)%bool eqn:H.
   + apply Bool.andb_true_iff in H. destruct H as [L C]. apply Nat.ltb_lt in L.
     unfold pass in C. apply Z.leb_le in C.
     replace (i+S a)%nat with (S i+a)%nat in B |- * by lia.
     assert (X:forall k,(k<S i)%nat -> safe d r k).
     { intros k V. destruct (Nat.eq_dec k i) as [->|N];[exact C|apply A;lia]. }
     destruct (IH (S i) L X B) as [[P Q] Y]. exact (conj (conj (Nat.le_trans _ _ _ (Nat.le_succ_diag_r _) P) Q) Y).
   + refine (conj (conj (le_n _) (Nat.le_add_r _ _)) (conj I0 (conj A _))).
     apply Bool.andb_false_iff in H. destruct H as [L|C].
     * apply Nat.ltb_ge in L. left;lia.
     * right. unfold pass in C. apply Z.leb_gt in C. exact (proj1 (Z.lt_nge _ _) C).
Qed.
End lin3e318_probe.

Module lin3e323_land.
Import lin3e12_unit2 lin3e41_tow lin3e38_lvl lin3e39_link lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e15_inst lin3e27_geo lin3e40_lvg
 lin3e38_sz lin3e257_gate lin3e316_wide lin3e316_cross lin3e255_tick lin3e38_win lin3e38_k2 lin3e12_inv2 lin3e27_cert lin3e257_measured lin3e258_scale
 lin3e18_geo lin3e318_ratio.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma bottom_ledger ka v : (3<=ka)%nat ->
 let d:=lowD ka v in let P:=dP d in
 LvD d /\ fixedClass d /\ dM d<=AP P /\
 LandOb (dcl d) P (dh d) (dc d) (dlo d) (AP P) /\
 (forall r,dlo d<=r<=AP P -> 4100<=KR P+4-3*r).
Proof.
 intros K d P.
 assert (R:RegSz P) by exact (regPL ka 1 K).
 destruct (wide_bounds _ R) as (A & B & H).
 split;[exact (root_ok ka (ka+5) (ka+6) v K)|].
 split;[exact (hres2_K ka K)|].
 split;[exact (proj1 (proj2 (toll_ratio P R)))|].
 split;[|intros r W;lia].
 intros r E [L U].
 change (Z.of_N (RloN2 P)<=r) in L.
 apply LandP2_G. refine (Wok2_land P (ka+5) (c2K ka) _ (wok2_K ka K) _ _).
 - rewrite Z2N.id by lia. exact E.
 - unfold RangeZ2. rewrite Z2N.id by lia. lia.
Qed.
Definition fresh_prefix d r xs := removelast (trR (KR (dP d)) r (map gz (gapsOf (dP d) xs))).
Lemma next_first d r xs :
 LvD d -> fixedClass d -> valid_writes d xs -> Firstd d r xs ->
 Firstd d (scaleR d r) (fresh_prefix d r xs).
Proof.
 intros D C (_ & _ & _ & V) (A & B & X).
 pose proof (proj1 (proj2 D)) as L.
 assert (N:0<=vL (dlam d) (dkap d) r).
 { destruct xs as [|x xs];[exact X|].
   rewrite X. change (0<=vL (dlam d) (dkap d) (scG (dlam d) (dkap d) x)).
   rewrite vL_scG. apply Z.mul_nonneg_nonneg;[lia|exact (Forall_inv V)]. }
 split;[exact (res_affL _ _ _ _ _ (mZ_pos _) A C)|]. split.
 - unfold scaleR,scG. unfold vL in N. lia.
 - unfold fresh_prefix. destruct (trR_hd (KR (dP d)) (map gz (gapsOf (dP d) xs)) r) as [tl Eq].
   rewrite Eq. destruct tl;[unfold scaleR;cbn [removelast];rewrite vL_scG;nia|reflexivity].
Qed.
End lin3e323_land.

Module lin3e323_place.
Import lin3e41_tow lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e15_cross lin3e27_geo lin3e27_inv lin3e20_zone lin3e30_carry lin3e40_cross
 lin3e257_gate lin3e257_exit lin3e316_cross lin3e227_upper lin3e257_measured lin3e18_geo lin3e323_land.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma fresh_exit d xs r :
 let P:=dP d in
 LvD d -> valid_writes d xs -> Firstd d r xs ->
 (forall x,dlo d<=x<=AP P -> 4100<=KR P+4-3*x) ->
 rAt (KR P) r (map gz (gapsOf P xs))=outR d r (length xs).
Proof.
 intros P D (_ & A & G & _) (_ & _ & H) Gap.
 pose proof (proj1 (proj2 D)) as L.
 assert (B:match xs with []=>True|x::_=>
     vL (dlam d) (dkap d) r=dlam d*vL (dlam d) (dkap d) x end).
 { destruct xs;[exact I|apply (vL_aff _ L);exact H]. }
 pose proof (proj1 (geoL_next _ _ (KR P) _ r G B)) as T.
 rewrite <-trR_last,(gzL_gapsOf P (dh d) (dc d) (dlam d) (dkap d) (dlo d) (AP P) Gap xs A).
 assert (E:length (trR (KR P) r (map (gOut (KR P)) xs))=S (length xs))
   by (rewrite trR_length,map_length;reflexivity).
 destruct (trR_hd (KR P) (map (gOut (KR P)) xs) r) as [tl X].
 rewrite X in E,T |- *. injection E as E. rewrite <-E. exact (exit_value _ _ _ _ L T).
Qed.
Definition bare P xs : list lev := [(gapsOf P xs,None,None)].
Definition paid_zone d r xs : list lev :=
 let P:=dP d in
 [(gapsOf P (fresh_prefix d r xs)++[(6*lin3e0_fastphi.LpF P)%N],
   Some (Z.to_N (outR d r (length xs)-tollL P)),None)].
Theorem bottom_place ka v xs r :
 let d:=lowD ka v in let P:=dP d in
 (3<=ka)%nat -> valid_writes d xs -> Firstd d r xs ->
 fits_before d r (length xs) (AP P) -> tollL P<=outR d r (length xs) ->
 valid_writes d (fresh_prefix d r xs) /\ length (fresh_prefix d r xs)=length xs /\
 Firstd d (scaleR d r) (fresh_prefix d r xs) /\
 forall X, AscV P X r (bare P xs) (Z.to_N X) (paid_zone d r xs).
Proof.
 intros d P K U F Fit Pay.
 destruct (bottom_ledger ka v K) as (D & C & A & Land & Gap).
 destruct (e27_trail_next P (dh d) (dc d) (dlam d) (dkap d) (dlo d)
   (AP P) (proj1 (proj2 D)) (CrossG [dcl d] P) (fun _=>I)
   (wide_step d D Land) Gap xs r U (proj1 F) (proj2 (proj2 F)) (proj1 (proj2 F)) Fit)
   as (Y & Valid & Len & _).
 refine (conj Valid (conj Len (conj (next_first _ _ _ D C U F) _))).
 intro X. pose proof (fresh_exit d xs r D U F Gap) as O.
 destruct D as (B & _ & (Ok & Run & H) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pos & _).
 assert (P0:(1<=P)%nat) by exact (Nat.le_trans 1 2 P (le_S _ _ (le_n _)) B).
 pose proof (ascV_placeG _ _ X _ _ None [] Ok Run ltac:(lia) P0 Y) as V.
 cbv zeta in V. fold P in O. rewrite O,<- (KR_KU _ P0) in V. unfold tollL in Pay.
 fold d P in Pos. exact (V ltac:(lia) ltac:(lia)).
Qed.
End lin3e323_place.

Module lin3e593_input.
Import Individual62 lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e15_cross lin3e35_mwin lin3e503_back lin3e15_ucls lin3e40_w3
 lin3e40_x lin3e593_tail.
Local Open Scope N_scope.
Lemma fourth_input P h c y :
 (5<=h<=P)%nat -> 8*N.of_nat P+11<=4^N.of_nat h ->
 (c mod 4=3)%Z ->
 Z.to_N ((AP P+16-(c-3)) mod mZ h)=y ->
 y<4^N.of_nat h -> y mod 256=200 -> okW (lowW y h) ->
 WokG (AP P) ucf3A P h c=true.
Proof.
 intros H B C Y V R O.
 destruct (split_tail y h (proj1 H) V R O) as (x & n & E & A & T).
 destruct (upgrade x n (uvi ucf3A) ltac:(vm_compute;split;congruence) A) as (l & s & D).
 destruct (upgrade x n (uvo ucf3A) ltac:(vm_compute;split;congruence) A) as (m & t & G).
 set (u:=lowW x n) in *.
 pose proof (okGS_len _ _ _ D) as L. pose proof (okGS_len _ _ _ G) as I.
 assert (W:length ((pD::u)++ordinaryTail)=h) by (rewrite <-E;apply lowW_length).
 assert (J:NF ((pD::u)++ordinaryTail)) by (rewrite <-E;apply NF_lowW).
 refine (WokG_word ucf3A P h c (pD::u) _ _ _ _ (proj2 H) C _ J W
   (okGS_D _ _ _ D) (okGS_D _ _ _ G) _ _).
 { change (Z.to_N ((AP P+16-(c-c mod 4)) mod mZ h)=Tv ((pD::u)++ordinaryTail)).
   rewrite C,Y;exact (eq_sym T). }
 all: rewrite length_app in L,I,W;unfold ordinaryTail in W;cbn [ucf3A uvi uvo length] in L,I,W;
   pose proof (pow4_Lp (length u+3)) as P1;
   replace h with (S (length u+3)) in B by (clear - R W Y u;lia);
   replace (length u+4)%nat with (S (length u+3)) in I by (clear - u;lia);rewrite LpN_S in I;(clear - B H I L P1 R u;lia).
Qed.
Lemma leading_ok x h : x<4^N.of_nat (S h) ->
 okW (lowW x h) -> okb (lowW x (S h))=true.
Proof.
 intros V O. assert (F:okW (lowW x (S h))).
 { cbn [lowW]. rewrite N.div_small by exact V. exact (conj O I). }
 destruct (ok_complete _ F) as (l & s & C). exact (okS_okb _ _ _ C).
Qed.
End lin3e593_input.
