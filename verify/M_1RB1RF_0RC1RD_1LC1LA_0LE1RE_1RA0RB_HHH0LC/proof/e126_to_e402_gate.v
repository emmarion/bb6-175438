(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import d18_to_d26_hand e0_to_e0_fastphi e126_to_e133_vlife e15_to_e17_bval e17_to_e54_endl e51_to_e107_sweep e54_to_e90_res
 e93_to_e191_boundary r_to_t_count.
From L3 Require lin3e126_frz2.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e126_foldz.
Import lin3r_rules lin3r_round lin3t_round lin3e90_dig lin3k_phi lin3b1_jump lin3d25_train lin3e50_btrain lin3e17_val lin3e82_word lin3e51_wakef lin3e51_vbf
 lin3e51_sweepv lin3e93_frz lin3e93_sweep lin3e107_frzv lin3e107_sweep lin3e107_cfold lin3e126_frz2 lin3e126_dv.
Definition mk2Z (n0 q : Z) : Z := (2 * (n0 + 4) * (2 * (n0 + 1) * (q + 1) + 2 * n0 * q + 4 * (n0 + 5) + 1))%Z.
Lemma mk2_Z n0 q : mk2Z (Z.of_nat n0) (Z.of_nat q) = Z.of_nat (mk2 n0 q). Proof. unfold mk2Z, mk2. lia. Qed.
Definition mdvZ (q : Z) : Z := (2 * (2 * q + 1) * (q + 1) + 2 * (2 * q + 3))%Z.
Lemma mdv_Z q : mdvZ (Z.of_nat q) = Z.of_nat (mdv q). Proof. unfold mdvZ, mdv. lia. Qed.
Definition mdeZ (q : Z) : Z := (2 * q * (2 * q + 2) + 4 * (2 * q + 3))%Z.
Lemma mde_Z q : mdeZ (Z.of_nat q) = Z.of_nat (mde q). Proof. unfold mdeZ, mde. lia. Qed.
Definition bneedG (p : nat) : N := 8 * lin3e0_fastphi.LpF (p - 1) + 4 * N.of_nat p + 12 - N.of_nat (fzcl p).
Definition bchkG (p : nat) (g2 : N) : bool :=
  (Nat.leb 3 p && (N.of_nat (fzcl p) <=? 8 * lin3e0_fastphi.LpF (p - 1) + 4 * N.of_nat p + 12)%N && (bneedG p <=? g2)%N)%bool.
Lemma bchkG_ok p g2 : bchkG p g2 = true ->
  (3 <= p)%nat /\ (bneedG p <= g2)%N /\ True /\
  exists Y, Tp :: T1 :: Y = enc (phiO (p - 1) (2 * Lp (p - 1) - 2)) /\ fzr p = T0 :: T1 :: Y /\
    (N.to_nat (bneedG p) + rl (Tp :: T1 :: Y) = 8 * Lp (p - 1) + 4 * (p - 1) + 9)%nat.
Proof.
  unfold bchkG. intro H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Nat.leb_le in H1. apply N.leb_le in H2. apply N.leb_le in H3.
  destruct (fzr_split p ltac:(lia)) as (Y & EY & EF).
  pose proof (fzcl_eq p) as EC. rewrite EF in EC. cbn [rl rtl] in EC.
  unfold bneedG in *. rewrite lin3e0_fastphi.LpF_eq in *. rewrite LpN_eq in *.
  split; [exact H1|]. split; [exact H3|]. split; [exact I|].
  exists Y. split; [exact EY|]. split; [exact EF|]. cbn [rl rtl]. lia.
Qed.
Tactic Notation "dif" hyp(H) ident(C) := match type of H with (if ?c then _ else _) = _ => destruct c eqn:C; [|try discriminate H] end.
Ltac nz0 ::= repeat match goal with H : context[mk2Z (2 * Z.of_nat ?q + 1)] |- _ => replace (2 * Z.of_nat q + 1)%Z with (Z.of_nat (2 * q + 1)) in * by lia
  | H : context[mk2Z (2 * Z.of_nat ?q)] |- _ => replace (2 * Z.of_nat q)%Z with (Z.of_nat (2 * q)) in * by lia end; rewrite ?mk2_Z, ?mdv_Z, ?mde_Z in *.
Definition vendV (s : sst) (g : N) : option sst :=
  match s with
  | (K1, Hd, q, Iv) =>
      if Nat.eqb (bres Iv) 2 then
        match Hd with
        | [hd] => if ((Z.of_nat hd <=? 1) && (8 <=? lval [hd] q Iv)
                      && (8 * lval [hd] q Iv + 4 * (mdvZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 24 <=? 32 * p4 q * (Z.of_nat hd + 1))
                      && (4 * (mdvZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 28 <=? Z.of_N g))%Z
                  then Some (K1, [], (2 + q)%nat, -8 * Iv + 8 + 32 * p4 q - Z.of_N g)%Z else None
        | _ => if ((1 <=? Z.of_nat q) && (8 <=? lval [] q Iv)
                   && (8 * lval [] q Iv + 4 * (mdvZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 20 <=? 32 * p4 q)
                   && (4 * (mdvZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 44 <=? Z.of_N g))%Z
               then (if (0 <=? -8 * Iv + 8 + 16 * p4 q - (4 * (mdvZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 44))%Z
                     then Some (K1, [0%nat], (1 + q)%nat, -8 * Iv + 8 + 16 * p4 q - Z.of_N g)%Z
                     else if (-8 * Iv + 8 + 16 * p4 q <? -5 * (Z.of_nat q + 1))%Z
                          then Some (K1, [1%nat], (1 + q)%nat, -8 * Iv + 8 + 16 * p4 q - Z.of_N g)%Z else None)
               else None
        end
      else None
  | (KE, Hd, q, Iv) =>
        match Hd with
        | [hd] => if ((Z.of_nat hd <=? 1) && (2 <=? lval [hd] q Iv)
                      && (8 * lval [hd] q Iv + 4 * (mdeZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 40 <=? 32 * p4 q * (Z.of_nat hd + 1))
                      && (4 * (mdeZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 24 <=? Z.of_N g))%Z
                  then Some (KE, [], (2 + q)%nat, -8 * Iv - 16 + 32 * p4 q - Z.of_N g)%Z else None
        | _ => if ((1 <=? Z.of_nat q) && (2 <=? lval [] q Iv)
                   && (8 * lval [] q Iv + 4 * (mdeZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 56 <=? 32 * p4 q)
                   && (4 * (mdeZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 40 <=? Z.of_N g))%Z
               then (if (0 <=? -8 * Iv - 16 + 16 * p4 q - (4 * (mdeZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 40))%Z
                     then Some (KE, [0%nat], (1 + q)%nat, -8 * Iv - 16 + 16 * p4 q - Z.of_N g)%Z
                     else if (-8 * Iv - 16 + 16 * p4 q <? -5 * (Z.of_nat q + 1))%Z
                          then Some (KE, [1%nat], (1 + q)%nat, -8 * Iv - 16 + 16 * p4 q - Z.of_N g)%Z else None)
               else None
        end
  | _ => None
  end.
Theorem vendVC_ok s g s' : vendV s g = Some s' -> StepOKC s (fun r => Dv *> [S0]^^(N.to_nat g) *> r) (10 + N.to_nat g) s'.
Proof.
  destruct s as [[[k Hd] q] Iv]. intro HV. destruct (bres_spec Iv) as (d & Ed & Hb). unfold vendV in HV. destruct k; [| |discriminate].
  - refine (land_norm KE Hd q Iv KE Dv g s' _). intro HH. unfold LandsAll.
    destruct Hd as [|hd [|hd2 Hd]]; [lands_nil (endword_tE_Dv_law_nil (bres Iv)) HV|lands_hd (endword_tE_Dv_law_hd (bres Iv) hd) HV|discriminate HH].
  - destruct (Nat.eqb (bres Iv) 2) eqn:CO; [|discriminate]. apply Nat.eqb_eq in CO. refine (land_norm K1 Hd q Iv K1 Dv g s' _). intro HH. unfold LandsAll. rewrite CO.
    destruct Hd as [|hd [|hd2 Hd]]; [lands_nil endword_t1_Dv_g2_law_nil HV|lands_hd (endword_t1_Dv_g2_law_hd hd) HV|discriminate HH].
Qed.
Definition vtrainV (s:sst) (hs:list N) (g:N) :=
  match vtrain s hs with Some a => vendV a g | None => None end.
End lin3e126_foldz.

Module lin3e402_gate.
Import lin3e82_word lin3e126_foldz lin3e93_sweep.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition oneEnd y t := -8*t+8+16*p4 y.
Definition evenEnd y t := -8*t-16+32*p4 y.
Lemma one_gate y t g :
 let n:=Z.of_nat y in let h:=Z.of_N g in
 1<=n -> 4*(mdvZ n+1)+32*n+80<=h ->
 bres t=2%nat -> 2*h<=t -> t+2*h<=2*p4 y ->
 vendV (K1,[],y,t) g = Some (K1,[0%nat],S y,oneEnd y t-h) /\
 12*Z.of_nat (S y)<=oneEnd y t-h.
Proof.
 intros n h N0 Size Mod Low Top.
 assert (M:0<=mdvZ n) by (unfold mdvZ;nia).
 unfold oneEnd,vendV,lval. cbv zeta. cbn [hv]. rewrite Mod.
 change (Z.of_nat 2) with 2. fold n h.
 repeat match goal with |- context[(?x <=? ?z)%Z] =>
   rewrite (proj2 (Z.leb_le x z) ltac:(lia)) end.
 split;[reflexivity|unfold n in *;lia].
Qed.
Lemma even_gate y t g :
 let n:=Z.of_nat y in let h:=Z.of_N g in
 1<=n -> 4*(mdeZ n+1)+32*n+80<=h ->
 bres t=2%nat -> 2*h<=t -> t+2*h<=4*p4 y ->
 vendV (KE,[0%nat],y,t) g = Some (KE,[],S (S y),evenEnd y t-h) /\
 12*Z.of_nat (S (S y))<=evenEnd y t-h.
Proof.
 intros n h N0 Size Mod Low Top.
 assert (M:0<=mdeZ n) by (unfold mdeZ;nia).
 unfold evenEnd,vendV,lval. cbv zeta. cbn [hv]. rewrite Mod.
 change (Z.of_nat 2) with 2. change (Z.of_nat 0) with 0. fold n h.
 repeat match goal with |- context[(?x <=? ?z)%Z] =>
   rewrite (proj2 (Z.leb_le x z) ltac:(lia)) end.
 split;[reflexivity|unfold n in *;lia].
Qed.
End lin3e402_gate.
