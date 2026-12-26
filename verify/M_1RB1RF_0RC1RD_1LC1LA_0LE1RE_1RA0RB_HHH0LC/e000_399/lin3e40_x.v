From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3e15_ucls lin3e15_cross lin3e15_inst lin3e39_ncfz lin3e40_lvg lin3e40_clsx.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition ucf3A : ucl := mkU 3 [lin3k_phi.pA; pDp; pB] [pB; lin3k_phi.pA; pB; pB] 9 8.
Definition ucf3C : ucl := mkU 3 [pC; pDp; pB] [pD; lin3k_phi.pA; pB; pB] 9 8.
Definition clsX : list ucl := [ucb3; ucf3A; ucf3C].
Lemma clsX_uOK : forallb (fun c => uOK c && (ue c <=? 100)%N && (0 <=? uD c) && (uD c <=? 1000))%bool clsX = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ucb3_run : URun ucb3.
Proof.
  intros l n x U rr Hn Hx HU. cbn [ucb3 ub uvi uvo udc ue].
  destruct (cxb_run l n x U rr Hn Hx HU) as (t & _ & R & _).
  apply multistep_evstep_iff. exists t. exact R.
Qed.
Lemma ucf3A_run : URun ucf3A.
Proof.
  intros l n x U rr Hn Hx HU. cbn [ucf3A ub uvi uvo udc ue].
  assert (HU' : Forall (fun d => (d <= 1)%nat) (U ++ [1%nat])) by (apply Forall_snoc1; [exact HU|lia]).
  destruct (cxf_run l n x (U ++ [1%nat]) rr Hn Hx HU') as (t & _ & R & _).
  replace ([2%nat] ++ U ++ dg [lin3k_phi.pA; pDp; pB] ++ [0%nat]) with ([2%nat] ++ (U ++ [1%nat]) ++ [0; 0; 2; 1; 1; 0]%nat)
    by (cbn [dg app]; rewrite <- !app_assoc; reflexivity).
  replace ([2%nat] ++ U ++ dg [pB; lin3k_phi.pA; pB; pB] ++ [0%nat]) with ([2%nat] ++ (U ++ [1%nat]) ++ [1; 1; 0; 1; 1; 1; 1; 0]%nat)
    by (cbn [dg app]; rewrite <- !app_assoc; reflexivity).
  apply multistep_evstep_iff. exists t. exact R.
Qed.
Lemma ucf3C_run : URun ucf3C.
Proof.
  intros l n x U rr Hn Hx HU. cbn [ucf3C ub uvi uvo udc ue].
  assert (HU' : Forall (fun d => (d <= 1)%nat) (U ++ [0%nat])) by (apply Forall_snoc1; [exact HU|lia]).
  destruct (cxf_run l n x (U ++ [0%nat]) rr Hn Hx HU') as (t & _ & R & _).
  replace ([2%nat] ++ U ++ dg [pC; pDp; pB] ++ [0%nat]) with ([2%nat] ++ (U ++ [0%nat]) ++ [0; 0; 2; 1; 1; 0]%nat)
    by (cbn [dg app]; rewrite <- !app_assoc; reflexivity).
  replace ([2%nat] ++ U ++ dg [pD; lin3k_phi.pA; pB; pB] ++ [0%nat]) with ([2%nat] ++ (U ++ [0%nat]) ++ [1; 1; 0; 1; 1; 1; 1; 0]%nat)
    by (cbn [dg app]; rewrite <- !app_assoc; reflexivity).
  apply multistep_evstep_iff. exists t. exact R.
Qed.
Definition ClsD (cl : ucl) : Prop := ClsOb cl /\ 0 <= uD cl <= 1000.
Theorem clsX_D cl : In cl clsX -> ClsD cl.
Proof.
  intro Hin. pose proof clsX_uOK as HB. rewrite forallb_forall in HB. specialize (HB cl Hin).
  apply andb_prop in HB as [HB H4]. apply andb_prop in HB as [HB H3]. apply andb_prop in HB as [H1 H2].
  apply N.leb_le in H2. apply Z.leb_le in H3, H4.
  split; [|split; assumption]. split; [exact H1|]. split; [|exact H2].
  cbn [clsX In] in Hin. destruct Hin as [<-|[<-|[<-|[]]]]; [exact ucb3_run|exact ucf3A_run|exact ucf3C_run].
Qed.
