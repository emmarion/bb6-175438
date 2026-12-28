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
Definition isZ (s : sst) : bool := match s with (K1, _, _, Iv) => Nat.eqb (bres Iv) 2 | _ => false end.
Definition pZ (s : sst) (p : nat) : nat := if isZ s then p - 1 else pX s p.
Definition bnZ (s : sst) (p : nat) : N := if isZ s then bneedG p else bnX s p.
Definition wakeF (Hd : list nat) (q : nat) (Iv : Z) (X0 : N) : option sst :=
  match Hd with
  | [hd] => if ((Z.of_nat hd <=? 1) && (0 <=? lval [hd] q Iv)
                && (4 * (mk2Z (2 * Z.of_nat q + 1) (Z.of_nat q) + 1) + 32 * Z.of_nat q + 46 <=? 4 * lval [hd] q Iv + 16 * p4 q * (1 - Z.of_nat hd))
                && (4 * (mk2Z (2 * Z.of_nat q + 1) (Z.of_nat q) + 1) + 32 * Z.of_nat q + 43 <=? Z.of_N X0))%Z
            then (if (0 <=? 4 * Iv + 2 - (4 * (mk2Z (2 * Z.of_nat q + 1) (Z.of_nat q) + 1) + 32 * Z.of_nat q + 40))%Z
                  then Some (KE, [0%nat], S q, 4 * Iv + 2 - (Z.of_N X0 - 3))%Z
                  else if (4 * Iv + 2 <? -5 * (Z.of_nat q + 1))%Z
                       then Some (KE, [1%nat], S q, 4 * Iv + 2 - (Z.of_N X0 - 3))%Z else None)
            else None
  | _ => if ((1 <=? Z.of_nat q) && (8 <=? lval [] q Iv)
             && (4 * (mk2Z (2 * Z.of_nat q) (Z.of_nat q) + 1) + 12 * Z.of_nat q + 18 <=? 4 * lval [] q Iv)
             && (4 * (mk2Z (2 * Z.of_nat q) (Z.of_nat q) + 1) + 12 * Z.of_nat q + 15 <=? Z.of_N X0))%Z
         then Some (KE, [], S q, 4 * Iv + 2 - (Z.of_N X0 - 3))%Z else None
  end.
(* Both even residues wake the same K1 contact. The room depends on
   the object, and the outgoing value is 4*Iv+5-room. *)
Definition wakeK (s:sst) room :=
  match s with
  | (K1,Hd,q,Iv) => if Nat.even (bres Iv) then wakeF Hd q Iv room else None
  | _ => None end.
Definition vfrzE (s:sst) p g :=
  if bchkG p g then wakeK s (6*LpN (p-1)) else None.
Definition vfrzZ (s : sst) (p : nat) (g2 : N) : option sst :=
  match s with
  | (K1, Hd, q, Iv) =>
      if Nat.eqb (bres Iv) 2 then (if bchkG p g2 then wakeF Hd q Iv (6*LpN (p-1)) else None) else vfrzX s p g2
  | _ => vfrzX s p g2
  end.
Tactic Notation "dif" hyp(H) ident(C) := match type of H with (if ?c then _ else _) = _ => destruct c eqn:C; [|try discriminate H] end.
Ltac nz0 ::= repeat match goal with H : context[mk2Z (2 * Z.of_nat ?q + 1)] |- _ => replace (2 * Z.of_nat q + 1)%Z with (Z.of_nat (2 * q + 1)) in * by lia
  | H : context[mk2Z (2 * Z.of_nat ?q)] |- _ => replace (2 * Z.of_nat q)%Z with (Z.of_nat (2 * q)) in * by lia end; rewrite ?mk2_Z, ?mdv_Z, ?mde_Z in *.
Theorem wake_even Hd q Iv X0 Y Far Beh obj Mo Mb s1 : (forall r, obj r = Mo *> r) -> (forall r, Beh r = Mb *> r) -> (forall r, obj r = fzV Y (Far r)) ->
  (forall D K3 l n r, sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
    cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) (Far r)) -[tm]->+ cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(N.to_nat X0 - 3) *> Beh r)) ->
  Nat.even (bres Iv) = true -> wakeF Hd q Iv X0 = Some s1 ->
  forall W G, Rep (K1, Hd, q, Iv) W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgK K1 Hd W l n ([S0]^^(N.to_nat G) *> obj r) -[tm]->* cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> Beh r) /\
  n' + clS s1 W' + N.to_nat G' + length Mb = n + cl K1 Hd W + N.to_nat G + length Mo.
Proof.
  intros EO EB EZ WT CE HV W G HR l0 n0 r0.
  apply Nat.even_spec in CE. destruct CE as (e & E).
  assert (He : e <= 1) by (destruct (bres_spec Iv); lia).
  assert (EO' : forall r, fzV Y (Far r) = Mo *> r) by (intro r; rewrite <-EZ; apply EO).
  rewrite EZ. refine (land_step K1 Hd q Iv KE (N.to_nat X0 - 3) _ _ Mo Mb s1 EO' EB _ W G HR l0 n0 r0).
  intro HH. unfold LandsAll. rewrite E. unfold wakeF in HV.
  destruct Hd as [|hd [|hd2 Hd]].
  - lands_hd (frozen_t1_law_nilN e He _ _ _ _ WT) HV.
  - lands_nil (frozen_t1_law_hdN e He _ _ _ _ WT hd) HV.
  - discriminate HH.
Qed.
Theorem vfrzE_ok s p g2 s1 : vfrzE s p g2 = Some s1 -> forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(N.to_nat g2) *> r)) -[tm]->*
  cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> trainR (map N.to_nat (dtsN (p - 1))) (Db *> [S0]^^(N.to_nat (g2 - bneedG p)) *> r)) /\
  n' + clS s1 W' + N.to_nat G' + length (fbL (p - 1) (N.to_nat (g2 - bneedG p))) = n + clS s W + N.to_nat G + length (fzBL p (N.to_nat g2)).
Proof.
  unfold vfrzE. destruct (bchkG p g2) eqn:CB; [|discriminate].
  destruct s as [[[k Hd] q] Iv]. intros HV W G HR. unfold wakeK in HV. destruct k; try discriminate HV.
  destruct (Nat.even (bres Iv)) eqn:CE; [|discriminate].
  destruct (bchkG_ok p g2 CB) as (Hp & Hg2 & _ & Y & EY & EF & HN).
  assert (Eg : N.to_nat g2 = N.to_nat (bneedG p) + N.to_nat (g2 - bneedG p)) by lia.
  rewrite dts_dtsN, Eg. set (g := N.to_nat (g2 - bneedG p)) in *. set (Nb := N.to_nat (bneedG p)) in *.
  refine (wake_even Hd q Iv (6 * LpN (p - 1)) Y (fun r => [S0]^^(Nb + g) *> r) (fun r => fbehind (p - 1) g r) (fun r => fzB p ([S0]^^(Nb + g) *> r)) _ _ s1
    (fun r => fzB_L p (Nb + g) r) (fun r => fbehind_L (p - 1) g r) _ _ CE HV W G HR).
  - intro r. unfold fzB, fzV. rewrite EF. reflexivity.
  - replace (N.to_nat (6 * LpN (p - 1))) with (6 * Lp (p - 1)) by (rewrite LpN_eq; lia). exact (wake_touch (p - 1) Y ltac:(lia) EY Nb g HN).
Qed.
Theorem vfrzZC_ok s p g2 s1 : vfrzZ s p g2 = Some s1 -> forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(N.to_nat g2) *> r)) -[tm]->*
  cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> trainR (map N.to_nat (dtsN (pZ s p))) (Db *> [S0]^^(N.to_nat (g2 - bnZ s p)) *> r)) /\
  n' + clS s1 W' + N.to_nat G' + length (fbL (pZ s p) (N.to_nat (g2 - bnZ s p))) = n + clS s W + N.to_nat G + length (fzBL p (N.to_nat g2)).
Proof.
  destruct s as [[[k Hd] q] Iv]. intros HV W G HR. unfold vfrzZ in HV. unfold pZ, bnZ, isZ.
  destruct k; try exact (vfrzXC_ok _ p g2 s1 HV W G HR).
  destruct (Nat.eqb (bres Iv) 2) eqn:CO; [|exact (vfrzXC_ok _ p g2 s1 HV W G HR)].
  refine (vfrzE_ok _ p g2 s1 _ W G HR). apply Nat.eqb_eq in CO.
  unfold vfrzE,wakeK. rewrite CO. exact HV.
Qed.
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
Inductive zobj := ZO (o : sobj) | ZV (hs : list N) (g : N).
Definition objZ (o : zobj) (r : side) : side :=
  match o with ZO o => objsV [o] r | ZV hs g => trainR (map N.to_nat hs) (Dv *> [S0]^^(N.to_nat g) *> r) end.
Definition olenZ1 (o : zobj) : nat := match o with ZO o => olen1 o | ZV hs g => tlenN hs + (10 + N.to_nat g) end.
Definition vobjZ (s : sst) (o : zobj) : option sst :=
  match o with
  | ZO (OB p g2) => match vfrzZ s p g2 with
                    | Some s1 => match vtrain s1 (dtsN (pZ s p)) with Some s2 => vend s2 false (g2 - bnZ s p) | None => None end
                    | None => None
                    end
  | ZO o => vobj s o
  | ZV hs g => match vtrain s hs with Some s1 => vendV s1 g | None => None end
  end.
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
