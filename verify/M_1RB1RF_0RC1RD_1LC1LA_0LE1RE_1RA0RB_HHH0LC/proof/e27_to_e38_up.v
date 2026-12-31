(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d18_to_d26_hand.
From L3 Require lin3e9_inv lin3e16_child lin3e27_geo.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d25_to_s5_absorb e12_to_e12_place e9_to_e16_pi r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e27_law.
Import lin3e16_child.
Local Open Scope Z_scope.
Section Carry.
Variable P : nat.
Let P0 := (2 * P + 3)%nat.
Let F := FF P0.
Definition CD : Z := 22 * F ^ 2 - 120 * (Z.of_nat P0 + 3) * (F + 1) - 127.
Definition U16' : Z := U16 P0.
Lemma U16'_nonneg : 0 <= U16'.
Proof. pose proof (U16_nonneg P0). unfold U16'. lia. Qed.
End Carry.
End lin3e27_law.

Module lin3e30_carry.
(* An ascent works with every left tape and every unchanged right
   continuation.  The labels on its return reconstruct the new row. *)
Import lin3r_rules lin3r_round lin3e9_inv lin3k_phi lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_ret lin3e12_place lin3e20_asc lin3e20_zone.
Definition WalkResult l P s n G z Rt X1 z' Rt' :=
  exists Bs a Rr,
    Arr l [] P s n G (denZ P z Rt) -[tm]->+ Walk l Bs a Rr /\
    ge2 Bs /\ (2<=a)%N /\
    gapsR Bs ([S0]^^(N.to_nat (a-2)) *> den Rr 0inf) =
      [S0]^^(N.to_nat (X1-2)) *> denZ P z' Rt'.
Definition AscR P s n G z X1 z' := forall Rt l, WalkResult l P s n G z Rt X1 z' Rt.
Definition AscV (P : nat) (X r : Z) (z : list lev) (X1 : N) (z' : list lev) : Prop :=
  forall s n G, (s <= 2 * LpN (S P))%N -> Z.of_N (6 + 3 * s + n) = X -> Z.of_N G = (r + Z.of_N (bOf (S P) s))%Z ->
  AscR P s n G z X1 z'.
Lemma ascR_place P s n G Gs ob z Bs s1 n1 Ge g : 1 <= P -> Crosses P s n G Gs Bs s1 n1 Ge -> Places P s1 Ge g ->
  AscR P s n G ((Gs, None, ob) :: z) (fst (newGs Bs (6 + 3 * s1 + n1)%N))
       ((snd (newGs Bs (6 + 3 * s1 + n1)%N) ++ [(6 * lin3b1_jump.LpN P)%N], Some g, ob) :: z).
Proof.
  intros HP (HB & _ & Cross) EPl Rt l0.
  set (Rz:=runsB P ob (runsZ (Pnx P) z Rt)).
  exists ((6+3*s1+n1)%N::Bs), (N.of_nat (6*Lp P+2)), (runsA P (Some g) Rz).
  split.
  - unfold Arr. cbn [btoks flat_map ls]. rewrite denZ_cons.
    eapply evstep_progress_trans;[apply Cross|].
    exact (place_walk l0 Bs P s1 n1 Ge g Rz HP EPl).
  - split;[constructor;[lia|exact HB]|]. split;[lia|].
    rewrite gapsR_cons,gapsR_new,denZ_cons,trailR_app,trailR_one.
    rewrite LpN_eq.
    replace (N.to_nat (N.of_nat (6*Lp P+2)-2)) with (N.to_nat (6*N.of_nat (Lp P))) by lia.
    reflexivity.
Qed.
Theorem ascV_nil P X r : 1 <= P -> (0 <= r - lin3d27_death.tollL P)%Z -> AscV P X r [] (Z.to_N X)
       [([(6 * lin3b1_jump.LpN P)%N], Some (Z.to_N (r - lin3d27_death.tollL P)), None)].
Proof.
  intros HP Hg s n G Hs EX EG.
  set (g := Z.to_N (r - lin3d27_death.tollL P)).
  assert (EPl : Places P s G g).
  { split; [exact Hs|]. unfold g. clear - EG Hg. lia. }
  rewrite <- EX,N2Z.id.
  exact (ascR_place P s n G [] None [] [] s n G g HP (crosses_nil _ _ _ _ Hs) EPl).
Qed.
End lin3e30_carry.

Module lin3e30_lv2.
Import lin3e20_zone.
Lemma newGs_vals : forall Bs Y X L, map Z.of_N (rev Bs) ++ [Z.of_N Y] = X :: L ->
  Z.of_N (fst (newGs Bs Y)) = X /\ snd (newGs Bs Y) = map (fun b => Z.to_N (b - 2)) L.
Proof.
  induction Bs as [|B Bs IH]; intros Y X L E.
  - cbn in E. injection E as E1 E2. subst. cbn. split; reflexivity.
  - cbn [rev] in E. rewrite map_app in E. cbn [map] in E.
    destruct (@exists_last _ L) as (L' & y & EL).
    { intro; subst L. apply (f_equal (@length Z)) in E. rewrite !app_length in E. cbn in E. lia. }
    subst L. rewrite app_comm_cons in E. apply app_inj_tail in E as [E1 E2].
    cbn [newGs]. destruct (newGs Bs B) as [X1 gs] eqn:EN. specialize (IH B X L' E1). rewrite EN in IH.
    cbn [fst snd] in IH |- *. destruct IH as [I1 I2]. split; [exact I1|]. rewrite map_app, I2. cbn [map].
    f_equal. f_equal. rewrite <- E2. lia.
Qed.
(* Every crossed label turns into a gap two cells shorter.  The token
   supplied by the row above becomes the final gap. *)
Lemma newGs_labels K rs Bs a X :
  map Z.of_N (rev Bs) = X :: map (fun x=>(K+6-3*x)%Z) rs ->
  fst (newGs Bs a) = Z.to_N X /\
  snd (newGs Bs a) = map (fun x=>Z.to_N (K+4-3*x)) rs ++ [(a-2)%N].
Proof.
  intros E. assert (J:map Z.of_N (rev Bs)++[Z.of_N a] =
    X::(map (fun x=>(K+6-3*x)%Z) rs++[Z.of_N a])) by (rewrite E;reflexivity).
  destruct (newGs_vals Bs a _ _ J) as [F B].
  split;[rewrite <-F,N2Z.id;reflexivity|].
  rewrite B,map_app,map_map. cbn [map]. f_equal.
  - apply map_ext. intro v. f_equal. lia.
  - f_equal. lia.
Qed.
End lin3e30_lv2.

Module lin3e32_lv2.
Import lin3r_round lin3t_round lin3b1_jump lin3m2_ahalf lin3e8_arith lin3e9_inv lin3e17_ret lin3e20_asc lin3e20_zone lin3e30_carry.
Lemma trR_snoc K gs : forall r g, trR K r (gs ++ [g]) = trR K r gs ++ [(g + 4 * rAt K r gs - K)%Z].
Proof. induction gs as [|a gs IH]; intros r g; cbn [app trR rAt]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma rAt_snoc K gs : forall r g, rAt K r (gs ++ [g]) = (g + 4 * rAt K r gs - K)%Z.
Proof. induction gs as [|a gs IH]; intros r g; cbn [app rAt]; [reflexivity|]. apply IH. Qed.
Lemma trR_split K gs r : trR K r gs = removelast (trR K r gs) ++ [rAt K r gs].
Proof.
  rewrite <- (trR_last K gs r). apply app_removelast_last.
  intro E. pose proof (trR_length K gs r) as HL. rewrite E in HL. discriminate.
Qed.
Lemma ascR_merge P s n G Gs g z Bs s1 n1 Ge PE rhoE nE c :
  Crosses P s n G Gs Bs s1 n1 Ge -> merges P s1 n1 Ge rhoE nE c -> PEof P=PE ->
  (c + usedFN (FE PE tE) rhoE rhoE + N.of_nat (cOv PE) <= g)%N ->
  AscR P s n G ((Gs, Some g, None) :: z) (fst (newGs Bs (5 + 3 * rhoE + nE)%N))
       ((snd (newGs Bs (5 + 3 * rhoE + nE)%N), None,
         Some (g - c - usedFN (FE PE tE) rhoE rhoE - N.of_nat (cOv PE))%N) :: z).
Proof.
  intros (HB & _ & Cross) (Hr & _ & M) Eq Room Rt l0.
  set (g':=(g-c-usedFN (FE PE tE) rhoE rhoE-N.of_nat (cOv PE))%N).
  exists Bs, (5+3*rhoE+nE)%N, (sRuns (WOv PE)++(S0,g')::runsZ (Pnx P) z Rt).
  split.
  - unfold Arr. cbn [btoks flat_map ls]. rewrite denZ_cons,denA_some.
    eapply evstep_progress_trans;[apply Cross|].
    specialize (M g (ls l0 (btoks Bs)) (denZ (Pnx P) z Rt) ltac:(clear - Room; lia)). rewrite Eq in M,Hr.
    refine (evstep_progress_trans _ _ _ _ M (ovf_walk _ _ _ _ _ _ _ _ Hr _)).
    unfold g'. clear - Room. lia.
  - split;[exact HB|]. split;[lia|].
    rewrite gapsR_new,denZ_cons. unfold runsA,runsB. rewrite Eq. reflexivity.
Qed.
End lin3e32_lv2.

Module lin3e34_tr.
Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e8_arith lin3e9_unit lin3e11_inv lin3e20_zone lin3e27_merge.
Local Open Scope Z_scope.
Lemma Forall_last_ne {A} (Q : A -> Prop) (d : A) : forall l, Forall Q l -> l <> [] -> Q (last l d).
Proof.
  induction l as [|x l IH]; intros H Hne; [congruence|]. destruct l as [|y l]; [exact (Forall_inv H)|].
  change (last (x :: y :: l) d) with (last (y :: l) d). apply IH; [exact (Forall_inv_tail H)|discriminate].
Qed.
Definition lst : Type := (list Z * N * option N * option N)%type.
Definition MRof (P : nat) (M : Z) : Z :=
  128 * 4 ^ Z.of_nat P * M + PEc (S P) (KR P) - psi (FE (2 * S P + 2) tE) 0 + Z.of_nat (cOv (2 * S P + 2)).
Section LvI.
Variables (P:nat) (M:Z).
Let L6 := (6 * lin3b1_jump.LpN P)%N.
Let K := KR P.
Let UKv := lin3d27_death.tollL P.
Let MR := MRof P M.
Definition B0of : Z := KR P + lin3d27_death.tollL P + 8 + MRof P M.
Let B0 := B0of.
Definition lvOf (s : lst) : lev := let '(rs, Gx, oa, ob) := s in (gapsOf P rs ++ [Gx], oa, ob).
Definition GI (s : lst) : Prop :=
  let '(rs, Gx, oa, ob) := s in
  match oa, ob with
  | None, None => B0 <= Z.of_N Gx
  | None, Some _ => K + UKv + 4 + 4 ^ Z.of_nat P <= Z.of_N Gx
  | Some g, None => Gx = L6 /\ MR + 4 <= Z.of_N g
  | Some g, Some _ => Gx = L6 /\ 4 ^ Z.of_nat P <= Z.of_N g
  end.
Definition newL (r : Z) (rs : list Z) : list Z := trR K r (map (gOut K) rs).
End LvI.
End lin3e34_tr.

Module lin3e38_up.
Import lin3e20_zone lin3e34_tr.
Local Open Scope Z_scope.
Definition rsOf (s : lst) : list Z := fst (fst (fst s)).
Definition zoneOf (P:nat) (lv : option lst) (z3 : list lev) : list lev := match lv with None => z3 | Some s => lvOf P s :: z3 end.
End lin3e38_up.
