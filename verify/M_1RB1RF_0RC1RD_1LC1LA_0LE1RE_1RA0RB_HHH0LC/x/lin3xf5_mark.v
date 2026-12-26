From L3 Require lin3e653_find lin3x92_cap lin3w14_rootg lin3e41_tow lin3e573_order lin3e9_unit lin3e223_place lin3i20_start lin3e257_measured lin3e27_geo lin3e504_hist lin3e555_order lin3e659_bound lin3e671_law lin3e696_room lin3e699_bound lin3e699_guard lin3e699_pin lin3e83_law lin3f68_mark lin3w02_s16gen lin3w13_rootg.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e659_bound lin3e699_pin lin3e27_geo lin3e83_law lin3e257_measured lin3e504_hist lin3e555_order lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Transparent lin3e309_factors.base_power pK lin3e309_factors.root_power.
Local Open Scope Z_scope.
From L3 Require Import lin3e573_order lin3e9_unit lin3e41_tow lin3e223_place lin3e653_find lin3e659_bound.
Local Open Scope Z_scope.
Local Opaque Z.pow.
(* lin3xf5_mark: the root row at the last turn q has at least TWO saved markers (so one gap stays behind a lean unit put at S q), and marker 0 at S q is over AP by one test *)
Lemma marker_two d r u : (1<u/2)%nat -> valueAt d r u 0<=AP (dP d) -> valueAt d r u 1<=AP (dP d) -> (1<wideMarker d r u)%nat.
Proof.
 intros U V W. unfold wideMarker.
 destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as (L & E & Good).
 destruct (boundary_at (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as [|[|w]];[exfalso|exfalso|lia];
  (destruct E as [E|E];[lia|]);apply Z.leb_gt in E;lia.
Qed.
Theorem last_two k : (7<=k)%nat -> 64<=pK k -> (4<=lastTurn k)%nat -> (1<wideMarker (lowD k 3) (due k 0%nat) (lastTurn k))%nat.
Proof.
 intros K P Q4. destruct (turn_spec k K) as (T & _ & All).
 destruct (lastTurn k) as [|p] eqn:E;[exfalso;lia|].
 pose proof (All p (Nat.lt_succ_diag_r p)) as A. unfold turnsOK in A. apply Z.ltb_lt in A. rewrite lin3w02_s16gen.charge_measured in A.
 unfold measured in A. replace (Z.of_nat (p+2)) with (Z.succ (Z.of_nat (S p))) in A by lia.
 rewrite Z.pow_succ_r in A by lia.
 pose proof (lin3w13_rootg.yq_pos k K) as Y.
 assert (X:1000<=lam2^Z.of_nat (S p)).
 { rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. assert (0<lam2^Z.of_nat p) by (apply Z.pow_pos_nonneg;[reflexivity|lia]).
   change lam2 with 68317413376 at 1. lia. }
 assert (N:0<=Yq k 20 5*(lam2*lam2^Z.of_nat (S p))) by (apply Z.mul_nonneg_nonneg;[lia|apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|lia]]).
 apply marker_two;[apply (Nat.div_le_lower_bound (S p) 2 2);lia| |].
 - rewrite lin3w13_rootg.dp_row. apply lin3w13_rootg.under_ap;[exact K|exact P|lia|].
   unfold gainAt. rewrite Nat.sub_0_r. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l.
   rewrite lin3w13_rootg.bp_form. apply lin3w13_rootg.band_const;[lia|exact X|].
   revert A N. generalize (Yq k 20 5*(lam2*lam2^Z.of_nat (S p))) (2^pK k). clear. intros. lia.
 - rewrite lin3w13_rootg.dp_row. apply lin3w13_rootg.under_ap;[exact K|exact P|lia|].
   assert (G:gainAt lam2 (S p) 1<=4*lam2^Z.of_nat (S p)).
   { unfold gainAt. replace (S p-1)%nat with p by lia. change (Z.of_nat 1) with 1. rewrite Z.pow_1_r,Nat2Z.inj_succ,Z.pow_succ_r by lia.
     assert (0<lam2^Z.of_nat p) by (apply Z.pow_pos_nonneg;[reflexivity|lia]). unfold muL. nia. }
   refine (Z.le_trans _ ((4*lam2^Z.of_nat (S p)+29)*Yq k 20 5*lin3i04_start.N1) _ _ _).
   { apply Z.mul_le_mono_nonneg_r;[rewrite lin3w13_rootg.n1_val;lia|]. apply Z.mul_le_mono_nonneg_r;lia. }
   rewrite lin3w13_rootg.bp_form. apply lin3w13_rootg.band_const;[lia|lia|].
   replace (Yq k 20 5*(lam2*(4*lam2^Z.of_nat (S p)))) with (4*(Yq k 20 5*(lam2*lam2^Z.of_nat (S p)))) by ring.
   revert A N. generalize (Yq k 20 5*(lam2*lam2^Z.of_nat (S p))) (2^pK k). clear. intros. lia.
Qed.
Theorem ap_zero k : (7<=k)%nat -> 64<=pK k ->
 lam2*lam2*2^35*2^pK k<=lin3i20_start.cL20*4096*measured k (lastTurn k) ->
 AP (upperP k)<valueAt (lowD k 3) (due k 0%nat) (S (lastTurn k)) 0.
Proof.
 intros K P H. apply (lin3w14_rootg.over_ap k (S (lastTurn k)) 0 K P ltac:(lia)).
 unfold gainAt. rewrite Nat.sub_0_r. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l.
 unfold measured in H. rewrite lin3w13_rootg.bp_form.
 set (q:=lastTurn k) in *. clearbody q.
 assert (L0:0<lam2) by (vm_compute;reflexivity).
 assert (E:lam2^Z.of_nat (q+2)=lam2*lam2^Z.of_nat (S q)).
 { replace (Z.of_nat (q+2)) with (Z.succ (Z.of_nat (S q))) by lia. apply Z.pow_succ_r. lia. }
 rewrite E in H. apply (Z.mul_le_mono_pos_l _ _ lam2 L0).
 refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) (Z.le_trans _ _ _ H (Z.eq_le_incl _ _ _)));ring.
Qed.
