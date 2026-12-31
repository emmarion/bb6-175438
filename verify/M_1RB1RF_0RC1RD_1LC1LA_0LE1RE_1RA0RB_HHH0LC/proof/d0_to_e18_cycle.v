(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk d18_to_d26_hand d25_to_s5_absorb e12_to_e12_place e15_to_e17_bval e9_to_e16_pi r2_to_r6_sym
 r_to_t_count.
From L3 Require lin3e17_ret lin3e9_inv lin3d38_level0 lin3e16_child lin3e17_word.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e9_ret.
Import lin3e9_inv.
Fixpoint gapsR (Bs : list N) (v : side) : side :=
  match Bs with
  | [] => v
  | X :: Bs' => gapsR Bs' ([S0]^^(N.to_nat (X - 2)) *> [S1]^^6 *> v)
  end.
Lemma gapsR_app A : forall B v, gapsR (A ++ B) v = gapsR B (gapsR A v).
Proof. induction A as [|X A IH]; intros B v; [reflexivity|]. cbn [app gapsR]. apply IH. Qed.
Lemma gapsR_trail Xs : forall X0 v,
  gapsR (rev (X0 :: Xs)) v = [S0]^^(N.to_nat (X0 - 2)) *> trailR (map (fun X => (X - 2)%N) Xs) ([S1]^^6 *> v).
Proof.
  induction Xs as [|X1 Xs IH]; intros X0 v.
  - reflexivity.
  - change (rev (X0 :: X1 :: Xs)) with (rev (X1 :: Xs) ++ [X0]). rewrite gapsR_app, IH. cbn [gapsR map trailR].
    reflexivity.
Qed.
End lin3e9_ret.

Module lin3d0_closure.
Import lin3r_round.
Local Open Scope nat_scope.
Lemma fw_walk L : forall W Y, walk L W = Some Y -> lin3w_episodes.fw L W = Y.
Proof.
  induction L as [|t L IH]; intros W Y H; cbn [walk] in H.
  - inversion H. reflexivity.
  - destruct (andb (2 <=? t) (nz W)); [|discriminate]. unfold lin3w_episodes.fw. cbn [fold_left]. apply IH. exact H.
Qed.
End lin3d0_closure.

Module lin3e13_turn.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e9_inv lin3e9_ret.
Local Open Scope nat_scope.
(* The head has walked back to the left end L; the side v lies behind the
   two zeros at the head. What the walk went over is in v only. *)
Notation ready L v := (lin3t_round.CHr L [] [Tp] v).
Lemma ready_zeros l K m v : lin3t_round.CHr l K (repeat Tp (S m)) v = lin3t_round.CHr l K [Tp] ([S0]^^m *> v).
Proof. unfold lin3t_round.CHr. cbn [repeat]. rewrite <- (app_nil_r (repeat Tp m)). change (Tp :: ?u) with ([Tp] ++ u). cbn [app rs]. rewrite rs_repP. reflexivity. Qed.
(* A walk over the labels Bs turns each into a gap and a marker. *)
Lemma walk_labels Bs l v : Forall (fun X => (2 <= X)%N) Bs -> ready (ls l (btoks Bs)) v -[tm]->* ready l (gapsR Bs v).
Proof.
  intro H. revert l v. induction H as [|X Bs HX _ IH]; intros l v; [apply evstep_refl|].
  cbn [btoks flat_map]. fold (btoks Bs). rewrite lin3w_wipe.ls_append. eapply evstep_trans; [|apply IH].
  rewrite N2Nat.inj_sub. exact (lin3s3_ret.walk_return [2; N.to_nat X] _ v ltac:(repeat constructor; lia)).
Qed.
Theorem walk_digits l n D v : D <> [] ->
  ready (ls (base l n) (stk D)) v -[tm]->* cfgR l n (enc (inc_head D)) v.
Proof.
  intro HD. assert (HS : sPO [Tp]) by (exists (@nil rt); auto).
  pose proof (walk_soundr _ _ _ (base l n) v (walk_stk D _ HD (sPO_nz _ HS)) HS) as H.
  unfold CHr in H. rewrite rs_app in H. exact H.
Qed.
Lemma rs_tl0_rep m R : rs (tl0 (repeat Tp (S m))) R = [S0]^^m *> R.
Proof. cbn [repeat tl0]. rewrite <- (app_nil_r (repeat Tp m)), rs_repP. reflexivity. Qed.
End lin3e13_turn.

Module lin3e20_asc.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3m2_ahalf lin3e9_inv lin3e9_ret lin3e17_ret.
Definition Arr (l0 : side) (Bs : list N) (P : nat) (s n G : N) (R : side) : Q * tape :=
  cfgR (ls l0 (btoks Bs)) (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> R).
Definition Walk (l0 : side) (Bs : list N) (a : N) (Rr : list run) : Q * tape :=
  ls l0 (btoks Bs) {{C}}> [S1] *> [S0]^^(N.to_nat a) *> den Rr 0inf.
Definition ge2 (Bs : list N) : Prop := Forall (fun X => (2 <= X)%N) Bs.
Lemma Walk_ls l0 A B a Rr : Walk (ls l0 (btoks B)) A a Rr = Walk l0 (A ++ B) a Rr.
Proof. unfold Walk. rewrite btoks_app, lin3w_wipe.ls_append. reflexivity. Qed.
Lemma walk_ready l Bs a Rr : ge2 Bs -> (2 <= a)%N ->
  Walk l Bs a Rr -[tm]->* lin3e13_turn.ready l (gapsR Bs ([S0]^^(N.to_nat (a - 2)) *> den Rr 0inf)).
Proof.
  intros G H. unfold Walk. replace (N.to_nat a) with (S (S (N.to_nat (a - 2)))) by lia. exact (lin3e13_turn.walk_labels Bs l _ G).
Qed.
Definition Crosses (P : nat) (s n G : N) (Gs Bs : list N) (s' n' Ge : N) : Prop :=
  ge2 Bs /\ (s' <= 2 * LpN (S P))%N /\
  forall l0 rr,
    cfgR l0 (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> trailR Gs rr) -[tm]->*
    cfgR (ls l0 (btoks Bs)) (N.to_nat n') (enc (phiO (S P) (N.to_nat s'))) (tc t1 *> [S0]^^(N.to_nat Ge) *> rr).
Lemma crosses_nil P s n G : (s <= 2 * LpN (S P))%N -> Crosses P s n G [] [] s n G.
Proof. intro H. split; [constructor|]. split; [exact H|]. intros l0 rr. apply evstep_refl. Qed.
(** a merged register runs over and leaves the mark of a walk *)
Lemma ovf_walk l0 Bs PE rho n G g R : (rho < LpN PE)%N -> (usedFN (FE PE tE) rho rho + N.of_nat (cOv PE) + g = G)%N ->
  cfgR (ls l0 (btoks Bs)) (N.to_nat n) (enc (fst (phiFN (FE PE tE) rho))) (tc tE *> [S0]^^(N.to_nat G) *> den R 0inf) -[tm]->+
  Walk l0 Bs (5 + 3 * rho + n)%N (sRuns (WOv PE) ++ (S0, g) :: R).
Proof.
  intros Hr E. eapply progress_evstep_trans; [exact (ovf_N _ _ _ _ _ _ _ _ Hr E)|].
  unfold Walk, lin3t_round.CHr. rewrite sRuns_den, lin3d40_bridge.den_cons1, <- (app_nil_r (repeat Tp _)), rs_repP. cbn [rs].
  replace (N.to_nat (5 + 3 * rho + n)) with (S (S (3 + (3 * N.to_nat rho + N.to_nat n)))) by lia. apply evstep_refl.
Qed.
End lin3e20_asc.

Module lin3e20_zone.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3d25_train lin3d28_dd lin3m2_ahalf lin3e9_inv lin3e9_ret lin3e12_place
 lin3e17_val lin3e17_ret lin3e20_asc.
Definition lev : Type := (list N * option N * option N)%type.
Definition PEof (P : nat) : nat := (2 * P + 4)%nat.
Definition Pnx (P : nat) : nat := (4 * P + 8)%nat.
Fixpoint trailRuns (Gs : list N) (Rr : list run) : list run :=
  match Gs with [] => Rr | G :: Gs' => (S1, 6%N) :: (S0, G) :: trailRuns Gs' Rr end.
Definition runsA (P : nat) (oa : option N) (Rr : list run) : list run :=
  match oa with None => Rr | Some g => trailRuns (dtsN P) ([(S1, 12%N); (S0, 1%N); (S1, 2%N); (S0, g)] ++ Rr) end.
Lemma trailRuns_den Gs Rr : den (trailRuns Gs Rr) 0inf = trailR Gs (den Rr 0inf).
Proof. induction Gs as [|G Gs IH]; [reflexivity|]. cbn [trailRuns den trailR]. rewrite IH. reflexivity. Qed.
Lemma denA_some P g Rr : den (runsA P (Some g) Rr) 0inf = train Long P (N.to_nat g) (den Rr 0inf).
Proof. unfold runsA,train. rewrite trailRuns_den,<-dts_dtsN. generalize (dtsN P). induction l as [|G l IH]; [reflexivity|]. cbn [trailR map trainR]. rewrite IH. reflexivity. Qed.
Definition runsB (P : nat) (ob : option N) (Rr : list run) : list run :=
  match ob with None => Rr | Some gf => sRuns (WOv (PEof P)) ++ (S0, gf) :: Rr end.
Fixpoint runsZ (P : nat) (z : list lev) (Rt : list run) : list run :=
  match z with
  | [] => Rt
  | (Gs, oa, ob) :: z' => trailRuns Gs (runsA P oa (runsB P ob (runsZ (Pnx P) z' Rt)))
  end.
Definition denZ (P : nat) (z : list lev) (Rt : list run) : side := den (runsZ P z Rt) 0inf.
Lemma trailR_app oa : forall ob v, trailR (oa ++ ob) v = trailR oa (trailR ob v).
Proof. induction oa as [|G oa IH]; intros ob v; [reflexivity|]. cbn [app trailR]. rewrite IH. reflexivity. Qed.
Lemma denZ_cons P Gs oa ob z Rt :
  denZ P ((Gs, oa, ob) :: z) Rt = trailR Gs (den (runsA P oa (runsB P ob (runsZ (Pnx P) z Rt))) 0inf).
Proof. exact (trailRuns_den _ _). Qed.
Lemma trailR_one G v : trailR [G] v = [S1]^^6 *> [S0]^^(N.to_nat G) *> v.
Proof. reflexivity. Qed.
Lemma gapsR_cons X Bs v : gapsR (X :: Bs) v = gapsR Bs ([S0]^^(N.to_nat (X - 2)) *> [S1]^^6 *> v).
Proof. reflexivity. Qed.
Fixpoint newGs (Bs : list N) (Y : N) : N * list N :=
  match Bs with
  | [] => (Y, [])
  | X :: Bs' => let '(X1, gs) := newGs Bs' X in (X1, gs ++ [(Y - 2)%N])
  end.
Lemma gapsR_new Bs : forall Y v,
  gapsR Bs ([S0]^^(N.to_nat (Y - 2)) *> v) = [S0]^^(N.to_nat (fst (newGs Bs Y) - 2)) *> trailR (snd (newGs Bs Y)) v.
Proof.
  induction Bs as [|X Bs IH]; intros Y v; [reflexivity|].
  cbn [gapsR newGs]. specialize (IH X ([S1]^^6 *> [S0]^^(N.to_nat (Y - 2)) *> v)).
  destruct (newGs Bs X) as [X1 gs]. cbn [fst snd] in *. rewrite IH, trailR_app. reflexivity.
Qed.
Lemma place_walk l0 Bs P s n G g Rt :
  1<=P -> Places P s G g ->
  Arr l0 Bs P s n G (den Rt 0inf) -[tm]->+
  Walk l0 ((6+3*s+n)%N::Bs) (N.of_nat (6*Lp P+2)) (runsA P (Some g) Rt).
Proof.
  intros HP EPl. pose proof (e12_place P s n G g (ls l0 (btoks Bs)) (den Rt 0inf) HP EPl) as Run.
  unfold Arr. eapply progress_evstep_trans; [exact Run|].
  unfold Walk. change (btoks ((6 + 3 * s + n)%N :: Bs)) with ([2; N.to_nat (6 + 3 * s + n)] ++ btoks Bs).
  rewrite lin3w_wipe.ls_append, denA_some, Nat2N.id.
  replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n) by lia. apply evstep_refl.
Qed.
(* The register at (s, n) in front of the gap G merges with the row behind it and
   leaves it at (i, m). The gap g behind the row pays the c cells in which the new word settles. *)
Definition merges p s n G i m c :=
 (i<LpN (PEof p))%N /\ (Z.of_N c<=4^Z.of_nat p)%Z /\ forall g l rr, (c<=g)%N ->
 cfgR l (N.to_nat n) (lin3k_phi.enc (phiO (S p) (N.to_nat s)))
    (tc t1 *> [S0]^^(N.to_nat G) *> train Long p (N.to_nat g) rr) -[tm]->*
 cfgR l (N.to_nat m) (lin3k_phi.enc (fst (phiFN (FE (PEof p) tE) i))) (tc tE *> [S0]^^(N.to_nat (g-c)) *> rr).
End lin3e20_zone.

Module lin3e11_inv.
Import lin3r13_tlaw lin3e8_arith lin3e9_unit lin3e9_inv.
Local Open Scope Z_scope.
Definition gapsOf (P : nat) (rs : list Z) : list N := map (fun r => Z.to_N (KR P + 4 - 3 * r)) rs.
Lemma AP_top P : (1 <= P)%nat -> AP P + 10 <= 2 * 4 ^ Z.of_nat (S P).
Proof. intro HP. rewrite (AP_closed P HP), <- (LpN_Z P). lia. Qed.
Lemma trR_snoc K l : forall r g, removelast (trR K r (l ++ [g])) = trR K r l.
Proof.
  induction l as [|x l IH]; intros r g; [reflexivity|]. cbn [app trR].
  destruct (trR K (x + 4 * r - K) (l ++ [g])) eqn:E; [exfalso; exact (trR_ne _ _ _ E)|].
  rewrite <- E. change (removelast (r :: trR K (x + 4 * r - K) (l ++ [g]))) with
    (match trR K (x + 4 * r - K) (l ++ [g]) with [] => [] | _ :: _ => r :: removelast (trR K (x + 4 * r - K) (l ++ [g])) end).
  rewrite E. rewrite <- E, IH. reflexivity.
Qed.
End lin3e11_inv.

Module lin3e16_turn.
Import lin3t_round lin3b1_jump lin3r13_psi lin3r19_jump lin3e9_unit.
Lemma psi_t1 q s : psi (FO q t1) s = (psi (FO q tE) s - 1)%Z.
Proof. unfold psi, cellsFN. cbn [phiFN fst snd tlen tc length]. lia. Qed.
Lemma bOf_psi q s : (s <= 2 * LpN q)%N ->
  Z.of_N (bOf q s) = (psi (FO q tE) s - psi (FO q tE) 0 + Z.of_nat (cQ q))%Z.
Proof.
  intro Hs. unfold bOf. pose proof (used_psi (FO q t1) s s (or_intror eq_refl) Hs ltac:(lia)) as E.
  rewrite N.sub_diag, !psi_t1 in E. lia.
Qed.
End lin3e16_turn.

Module lin3e27_merge.
Import lin3s7_blk lin3t_round lin3b1_jump lin3r13_psi lin3r20_jumpc lin3e9_unit lin3e15_psi lin3e17_law lin3e17_bval.
Definition Cw (q : nat) (hb : bool) : Z :=
  (psi (FO q tE) 0 - Z.of_nat (cQ q) - 1 - Kc (FO q t1) (regN hb))%Z.
Definition OGc (q : nat) (K : Z) : Z :=
  (- (32 * 4 ^ Z.of_nat (q - 1) + 1) * (K + Cw q true) + K - 3 * Z.of_N (offR (FO q t1) (regN true)) + CB q 0)%Z.
Definition PEc (q : nat) (K : Z) : Z :=
  (- 32 * (4 ^ Z.of_nat (q - 1) * (K + Cw q true) - cK (q - 1)) + 2048 * 4 ^ Z.of_nat (2 * q - 3)
   + 12 - 4 * Z.of_nat (2 * q + 2) - 8)%Z.
(* The price of an index is the value of its word. *)
Lemma entry_price q hb w : okG w -> length w = q -> (Z.of_N (bOf q (stOf q hb (idx w))) + Cw q hb = Ew w)%Z.
Proof.
  intros K L. destruct (okG_blk w K) as (_ & R & _). rewrite L in R.
  rewrite (lin3e16_turn.bOf_psi q _ (stOf_max q hb _ R)). pose proof (lin3e16_turn.psi_t1 q (stOf q hb (idx w))) as T.
  rewrite (lin3e17_word.stOf_psi_G q hb w K L) in T. unfold Cw. lia.
Qed.
(* A register of size P at index a with counter b, met before a gap G,
   has price x. After the merge the index i and the counter m follow
   two laws linear in x: the token does not see c, and the value falls by c as the gap does. *)
Import lin3e20_zone.
(* The register a with the counter b stands G blanks in front of what lies behind the gap H, after it met the marker in front of H at the price x.
   The contact costs at most 32 P + 24 cells of H. *)
Definition contactOver P (H:N) x G a b :=
 (a<=2*LpN (S P))%N /\ (6<=G<=H /\ H<=G+32*N.of_nat P+24)%N /\
 (Z.of_N (bOf (S P) a)+(Z.of_N H-4-Z.of_N G)=KR P-4*x)%Z /\
 (3*Z.of_N a+Z.of_N b=KR P-3*x)%Z.
Definition contactData P := contactOver P (6*LpN P).
Definition costData P x i m c :=
 (3*Z.of_N i+Z.of_N m+3=(128*4^Z.of_nat P+1)*x+OGc (S P) (KR P))%Z /\
 (psi (FE (PEof P) tE) i+Z.of_N c=128*4^Z.of_nat P*x+PEc (S P) (KR P)+4)%Z.
End lin3e27_merge.
