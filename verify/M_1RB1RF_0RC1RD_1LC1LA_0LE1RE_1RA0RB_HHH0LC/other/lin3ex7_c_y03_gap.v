From L3 Require lin3e223_place lin3e227_upper lin3e257_measured lin3e259_index lin3e27_geo lin3e309_factors lin3e504_hist lin3e555_order lin3e573_order lin3e659_bound lin3e671_law lin3e697_power lin3e699_guard lin3e83_law lin3ex7_c_w11_tests lin3ex7_c_w28_child lin3ex7_c_w41_level lin3ex7_c_w48_fast lin3ex7_c_y03_num lin3ex7_pow lin3f18_sweep lin3i04_start lin3v15_empty lin3w17_root lin3w23_child lin3w24_rootg lin3x05_child.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e83_law lin3e223_place lin3e227_upper lin3e257_measured lin3e309_factors lin3e504_hist lin3e555_order lin3e671_law lin3e697_power lin3e573_order lin3e259_index.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate Z.pow.
From L3 Require Import lin3i04_start lin3e699_guard.
Local Open Scope Z_scope.
Local Opaque rootDate Z.pow lastTurn.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
From L3 Require Import lin3ex7_pow lin3ex7_c_w11_tests lin3ex7_c_w48_fast lin3ex7_c_y03_num.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Opaque rootDate Z.pow lastTurn pK lin3e35_kap.P0K Yq.
Definition gapT (k:nat) (C:Z) : bool := (6<=?C) &&& if Z.even C then leZ (powU2 k (lam2*2^35)) (pairD (C/2-2) (lam2^4*lowY k)) else leZ (powU2 k (lam2*2^35)) (pairD (C/2-1) (lam2^3*lowY k)).
Definition ogapT (k:nat) (C:Z) : bool := (6<=?C) &&& Z.odd C &&& leZ (powU2 k (lam2*2^35)) (pairD (C/2-1) (lam2^4*lowY k)).
Definition liftT (k:nat) (Q:Z) : bool := (1<=?Q) &&& leZ (mulU (zpU (upN (lam2,0)) (Q+1)) (upN (1001*massY k,0))) (powD2 k (31999*N2)).
Lemma gain_ev l u a b : Z.of_nat u=2*a+b -> 0<=a -> 0<=b -> lin3e555_order.gainAt l u (Z.to_nat a)=(muL l*l)^a*l^b.
Proof.
 intros U A B. unfold lin3e555_order.gainAt. replace (Z.of_nat (u-Z.to_nat a)) with (a+b) by lia. rewrite Z2Nat.id by exact A.
 rewrite Z.pow_mul_l,Z.pow_add_r by lia. ring.
Qed.
Lemma g35 : 0<=lam2*2^35. Proof. vm_compute. discriminate. Qed.
Lemma g3 : 0<=lam2^3. Proof. vm_compute. discriminate. Qed.
Lemma g4 : 0<=lam2^4. Proof. vm_compute. discriminate. Qed.
Theorem gap_ok k C : (7<=k)%nat -> 64<=pK k -> Z.of_nat (rootDate k)=C -> gapT k C=true -> lin3f18_sweep.seedGap k.
Proof.
 intros K P V T. unfold gapT in T. apply both in T. destruct T as (C6 & T). apply Z.leb_le in C6. pose proof (Z.div_mod C 2 ltac:(discriminate)) as D. rewrite (Zmod_even C) in D.
 pose proof (low_nn k K) as Cy. assert (H:Z.of_nat (rootDate k/2)=C/2) by (rewrite Nat2Z.inj_div,V;reflexivity).
 destruct (Z.even C) eqn:Ev.
 - pose proof (leZ_bounds _ _ _ _ (powU2_ok k _ g35) (pairD_ok (C/2-2) _ ltac:(clear - C6 D;lia) (Z.mul_nonneg_nonneg _ _ g4 Cy)) T) as B.
   apply (lin3w17_root.seed_gap_ap k (Z.to_nat (C/2-2)) K P).
   + apply Nat2Z.inj_le. rewrite Nat2Z.inj_add,H,Z2Nat.id by (clear - C6 D;lia). clear. lia.
   + rewrite (gain_ev lam2 (rootDate k) (C/2-2) 4 ltac:(rewrite V;clear - D;lia) ltac:(clear - C6 D;lia) ltac:(discriminate)). fold paired.
     unfold base_power. rewrite <-(Z.mul_assoc (paired^(C/2-2))). exact B.
 - pose proof (leZ_bounds _ _ _ _ (powU2_ok k _ g35) (pairD_ok (C/2-1) _ ltac:(clear - C6 D;lia) (Z.mul_nonneg_nonneg _ _ g3 Cy)) T) as B.
   apply (lin3w23_child.seed_gap_odd k (Z.to_nat (C/2-1)) K P).
   + apply Nat2Z.inj. rewrite Nat2Z.inj_mod,V. change (Z.of_nat 2) with 2. rewrite Zmod_even,Ev. reflexivity.
   + apply Nat2Z.inj_le. rewrite Nat2Z.inj_add,H,Z2Nat.id by (clear - C6 D;lia). clear. lia.
   + rewrite (gain_ev lam2 (rootDate k) (C/2-1) 3 ltac:(rewrite V;clear - D;lia) ltac:(clear - C6 D;lia) ltac:(discriminate)). fold paired.
     unfold base_power. rewrite <-(Z.mul_assoc (paired^(C/2-1))). exact B.
Qed.
Lemma mark_next (u a:nat) : u=(2*a+1)%nat -> lin3e259_index.markerAt 2 (S u)=(a+1)%nat.
Proof. intros ->. rewrite lin3v15_empty.mk_even;replace (S (2*a+1))%nat with ((a+1)*2)%nat by lia;[apply Nat.div_mul|apply Nat.Div0.mod_mul];discriminate. Qed.
Theorem ogap_ok k C : (7<=k)%nat -> 64<=pK k -> Z.of_nat (rootDate k)=C -> ogapT k C=true -> lin3x05_child.occGap k.
Proof.
 intros K P V T. unfold ogapT in T. apply both in T. destruct T as (T & G). apply both in T. destruct T as (C6 & Od). apply Z.leb_le in C6.
 pose proof (Z.div_mod C 2 ltac:(discriminate)) as D. rewrite (Zmod_odd C),Od in D. pose proof (low_nn k K) as Cy.
 pose proof (leZ_bounds _ _ _ _ (powU2_ok k _ g35) (pairD_ok (C/2-1) _ ltac:(clear - C6 D;lia) (Z.mul_nonneg_nonneg _ _ g4 Cy)) G) as B.
 apply (lin3ex7_c_w28_child.occ_gap k (Z.to_nat (C/2-1)) K P).
 - rewrite (mark_next (rootDate k) (Z.to_nat (C/2)) ltac:(clear - V D C6;lia)). clear - C6 D. lia.
 - rewrite (gain_ev lam2 (S (rootDate k)) (C/2-1) 4 ltac:(rewrite Nat2Z.inj_succ,V;clear - D;lia) ltac:(clear - C6 D;lia) ltac:(discriminate)). fold paired.
   unfold base_power. rewrite <-(Z.mul_assoc (paired^(C/2-1))). exact B.
Qed.
Theorem lift_ok k Q : (7<=k)%nat -> 64<=pK k -> Z.of_nat (lastTurn k)=Q -> liftT k Q=true ->
 (0<lin3e659_bound.wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (S (lastTurn k)))%nat.
Proof.
 intros K P V T. unfold liftT in T. apply both in T. destruct T as (Q1 & T). apply Z.leb_le in Q1. pose proof (mass_nn k K) as M.
 apply (lin3ex7_c_w41_level.zero_lift k K P).
 assert (G:lin3e555_order.gainAt lam2 (S (lastTurn k)) 0=lam2^(Q+1)).
 { unfold lin3e555_order.gainAt. rewrite Nat.sub_0_r,Nat2Z.inj_succ,V. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. unfold Z.succ. ring. }
 rewrite G. assert (N0:0<=31999*N2) by (vm_compute;discriminate). assert (Lp:0<=lam2^(Q+1)) by (apply Z.pow_nonneg;exact lam2_nn).
 assert (B:31999<=lam2^(Q+1)).
 { refine (Z.le_trans _ (lam2^1) _ _ _);[rewrite Z.pow_1_r;vm_compute;discriminate|]. apply Z.pow_le_mono_r;[vm_compute;reflexivity|clear - Q1;lia]. }
 assert (M1:0<=1001*massY k) by (clear - M;lia). assert (Q2:0<=Q+1) by (clear - Q1;lia).
 pose proof (leZ_bounds _ _ _ _ (mulU_ok _ _ _ _ Lp M1 (zpU_ok lam2 _ (Q+1) lam2_nn Q2 (UB_const _ lam2_nn)) (UB_const (1001*massY k) M1)) (powD2_ok k _ N0) T) as H.
 set (p:=lam2^(Q+1)) in *. clearbody p.
 replace (31999*(N2*2^pK k)) with (31999*N2*2^pK k) by ring. refine (Z.le_trans _ _ _ _ H).
 replace ((1000*p+31999)*Yq k 20 5*N1) with ((1000*p+31999)*massY k) by (unfold massY;ring). replace (p*(1001*massY k)) with ((1000*p+p)*massY k) by ring.
 apply Z.mul_le_mono_nonneg_r;[exact M|clear - B;lia].
Qed.
Theorem first_toll k C : (7<=k)%nat -> rootT k First C=true ->
 tollL (upperP k)<=lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (rootDate k) (rootDate k/2).
Proof.
 intros K H. destruct (root_ok k First C K H) as (V & P & _). unfold rootT in H. apply both in H. destruct H as (H & T). apply both in H. destruct H as (H & _). apply both in H. destruct H as (H & _).
 apply both in H. destruct H as (_ & C4). apply Z.leb_le in C4. cbn [classT] in T.
 assert (E:rootDate k=Z.to_nat C) by (clear - V;lia). rewrite E.
 apply (lin3w24_rootg.over_toll k _ _ K P (half_le C C4)). rewrite (mid_gain C C4).
 exact (above_ok k C K C4 (midL C) (lam2*2^37) 3 (mid_nn C) ltac:(vm_compute;discriminate) ltac:(discriminate) T).
Qed.
End WidthS.
