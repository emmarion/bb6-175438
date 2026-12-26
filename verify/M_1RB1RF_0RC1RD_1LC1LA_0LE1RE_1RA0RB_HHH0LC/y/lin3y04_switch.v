From L3 Require lin3e137_cnt lin3e257_measured lin3e27_geo lin3e309_factors lin3e504_hist lin3e555_order lin3e659_bound lin3e699_guard lin3e705_end lin3e705_gate lin3e83_law lin3f68_mark lin3i04_start lin3w08_pow lin3w11_tests lin3w13_rootg lin3w27_under lin3w57_fast lin3w58_rest lin3w59_read lin3w60_band lin3y04_num.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e83_law lin3e257_measured lin3e309_factors lin3e504_hist lin3e555_order.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate Z.pow.
From L3 Require Import lin3i04_start lin3e699_guard.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate Z.pow lastTurn.
From L3 Require Import lin3w08_pow lin3w11_tests lin3w57_fast lin3y04_num.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate Z.pow lastTurn pK lin3e35_kap.P0K Yq.
Definition markT (k:nat) (Q:Z) : bool := (2<=?Q) &&& leZ (mulU (zpU (upN (lam2,0)) Q) (upN (1001*massY k,0))) (powD2 k (31999*N2)).
Definition kLz (m:nat) : Z := ((46*(4^(Z.of_nat m+2)-1))/3+12-Z.of_nat m-(if Nat.even m then 4 else 5))/2.
Definition cntZ (m:nat) : Z := if Nat.even m then kLz m else kLz m+1.
Definition leftT (m:nat) (Q:Z) : bool := let v:=kLz m in let r:=cntZ m-2*(22+4*Q)-(if Z.even (cntZ m) then 2 else 1) in
 (0<=?Q) &&& (3*(2*v+Z.of_nat m+(if Nat.even m then 4 else 5)-12)=?46*(4^(Z.of_nat m+2)-1)) &&& (0<=?r) &&& Z.odd (r/2).
Definition switchT (m k:nat) (Q:Z) : bool := markT k Q &&& leftT m Q.
Theorem mark_ok k Q : (7<=k)%nat -> 64<=pK k -> Z.of_nat (lastTurn k)=Q -> markT k Q=true ->
 (0<lin3e659_bound.wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (lastTurn k))%nat.
Proof.
 intros K P V T. unfold markT in T. apply both in T. destruct T as (Q1 & T). apply Z.leb_le in Q1. pose proof (mass_nn k K) as M.
 assert (Q2:(2<=lastTurn k)%nat) by (clear - Q1 V;lia).
 apply lin3f68_mark.marker_pos;[apply Nat.div_str_pos;lia|].
 rewrite lin3w13_rootg.dp_row. apply (lin3w27_under.under_ap_sharp k (lastTurn k) 0 K P ltac:(lia)).
 assert (G:lin3e555_order.gainAt lam2 (lastTurn k) 0=lam2^Q).
 { unfold lin3e555_order.gainAt. rewrite Nat.sub_0_r,V. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. ring. }
 rewrite G. assert (N0:0<=31999*N2) by (vm_compute;discriminate). assert (Lp:0<=lam2^Q) by (apply Z.pow_nonneg;exact lam2_nn).
 assert (B:31999<=lam2^Q).
 { refine (Z.le_trans _ (lam2^1) _ _ _);[rewrite Z.pow_1_r;vm_compute;discriminate|]. apply Z.pow_le_mono_r;[vm_compute;reflexivity|clear - Q1;lia]. }
 assert (M1:0<=1001*massY k) by (clear - M;lia). assert (Q0:0<=Q) by (clear - Q1;lia).
 pose proof (leZ_bounds _ _ _ _ (mulU_ok _ _ _ _ Lp M1 (zpU_ok lam2 _ Q lam2_nn Q0 (UB_const _ lam2_nn)) (UB_const (1001*massY k) M1)) (powD2_ok k _ N0) T) as H.
 unfold base_power. set (p:=lam2^Q) in *. clearbody p.
 replace (31999*(N2*2^pK k)) with (31999*N2*2^pK k) by ring. refine (Z.le_trans _ _ _ _ H).
 replace ((1000*p+31999)*Yq k 20 5*N1) with ((1000*p+31999)*massY k) by (unfold massY;ring). replace (p*(1001*massY k)) with ((1000*p+p)*massY k) by ring.
 apply Z.mul_le_mono_nonneg_r;[exact M|clear - B;lia].
Qed.
Local Transparent lin3e137_cnt.cntA.
Lemma even_z (n:nat) z : Z.of_nat n=z -> Nat.even n=Z.even z.
Proof.
 intros <-. destruct (Nat.Even_or_Odd n) as [(x & ->)|(x & ->)].
 - rewrite Nat2Z.inj_mul,Nat.even_mul,Z.even_mul. reflexivity.
 - rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Nat.even_add,Z.even_add,Nat.even_mul,Z.even_mul. reflexivity.
Qed.
Theorem left_ok m k Q : Z.of_nat (lastTurn k)=Q -> leftT m Q=true -> Nat.even (lin3e705_end.turnsLeft m (lin3e705_gate.tailPairs (lastTurn k)))=false.
Proof.
 intros V T. unfold leftT in T. cbv zeta in T. do 3 (apply both in T;let A:=fresh "A" in destruct T as (T & A)). apply Z.leb_le in A0. apply Z.eqb_eq in A1. clear T.
 assert (Kv:Z.of_nat (lin3e137_cnt.kL m)=kLz m).
 { apply (lin3e137_cnt.kL_num m _ _ _ eq_refl eq_refl). rewrite Nat2Z.inj_add. change (Z.of_nat 2) with 2. exact A1. }
 assert (Cv:Z.of_nat (lin3e137_cnt.cntA m false)=cntZ m) by (unfold lin3e137_cnt.cntA,cntZ;destruct (Nat.even m);[exact Kv|rewrite Nat2Z.inj_succ,Kv;reflexivity]).
 unfold lin3e705_end.turnsLeft,lin3e705_end.leftCount,lin3e705_gate.tailPairs. rewrite (even_z _ _ Cv).
 revert Cv V A A0. generalize (lin3e137_cnt.cntA m false) (lastTurn k) (cntZ m). clear. intros c t z Cv V A A0.
 set (l:=if Z.even z then 2 else 1) in *. set (l':=(if Z.even z then 2 else 1)%nat). assert (L:Z.of_nat l'=l) by (unfold l,l';destruct (Z.even z);reflexivity). clearbody l l'.
 assert (E:Z.of_nat (c-2*(18+4*S t)-l')=z-2*(22+4*Q)-l) by lia.
 assert (U:Z.of_nat ((c-2*(18+4*S t)-l')/2)=(z-2*(22+4*Q)-l)/2) by (rewrite Nat2Z.inj_div,E;reflexivity). rewrite (even_z _ _ U). pose proof (Z.negb_odd ((z-2*(22+4*Q)-l)/2)) as N. rewrite A in N. symmetry. exact N.
Qed.
Theorem switch_ok m k Q : (7<=k)%nat -> 64<=pK k -> Z.of_nat (lastTurn k)=Q -> switchT m k Q=true ->
 (0<lin3e659_bound.wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (lastTurn k))%nat /\ Nat.even (lin3e705_end.turnsLeft m (lin3e705_gate.tailPairs (lastTurn k)))=false.
Proof. intros K P V T. unfold switchT in T. apply both in T. destruct T as (A & B). exact (conj (mark_ok k Q K P V A) (left_ok m k Q V B)). Qed.
Theorem tight_switch k : (7<=k)%nat -> lin3w58_rest.tightFour k (lastTurn k) -> lin3w59_read.switchBand k (lastTurn k).
Proof.
 intros K H. apply (lin3w60_band.switch_band k K). unfold lin3w58_rest.tightFour in H. unfold lin3w60_band.switchFour. cbv zeta in *.
 assert (P:0<2^pK k) by (apply Z.pow_pos_nonneg;[reflexivity|rewrite scale_ok;exact (scale_nn k)]). lia.
Qed.
