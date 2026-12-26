From Coq Require Import Lia. Unset Lia Cache. Unset Nia Cache.
(* lin3z09: reading and writing the tape register in linear time with small constants, for L3 = 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC.
   Every function is PROVEN EQUAL to the one it replaces:
     regR Dg T    = rle_cells (S0 :: flat (enc Dg) ++ tc T)      digits to runs without the cells
     parseRY RR   = lin3s11_frame.parse7R RR                     small quotients by table
     decodeY Dg T = lin3e0_sim7.decodeW Dg T                     value by constructors, one division by 3 as an automaton (dv3)
     memY P Dg    = lin3s9_uo.memOKQ P Dg                        four letters are looked at before the fresh word is built
     wtryY        = lin3r4_win.wtry                              the next split is tried only when this one fails (wtry tries all 24)
     BEY          = lin3s12_aend.BEc                             constructors *)
From BusyCoq Require Import Individual62.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_dec lin3b2_fast lin3e0_sim7 lin3s4_sim.
From L3 Require Import lin3s11_frame lin3s9_fresh lin3s9_uo.
From L3 Require lin3e0_fastphi lin3r4_win lin3s2_train lin3s12_aend lin3z09_blk.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.

(* ---------- writing ---------- *)
Fixpoint goD (Dg : list nat) (R : list run) : list run :=
  match Dg with
  | [] => R
  | d :: D1 => let r := goD D1 R in
    let r1 := match r with (S1, k) :: r' => (S1, (k + 3)%N) :: r' | _ => (S1, 3%N) :: r end in
    match d with O => r1 | _ => (S0, N.of_nat d) :: r1 end
  end.
Definition regR (Dg : list nat) (T : tailT) : list run := pushc S0 (goD Dg (rle_cells (tc T))).
Lemma cells_dt d cs : flat (dt d) ++ cs = repeat S0 d ++ S1 :: S1 :: S1 :: cs.
Proof.
  destruct d as [|k]; [reflexivity|]. cbn [dt]. unfold flat. rewrite flat_map_app. change (S k) with (1 + k)%nat. rewrite <- !app_assoc.
  induction k as [|k IH]; [reflexivity|]. cbn [repeat flat_map rc app]. cbn [repeat flat_map rc app] in IH. rewrite IH. reflexivity.
Qed.
Lemma push111 R : pushc S1 (pushc S1 (pushc S1 R)) = match R with (S1, k) :: r' => (S1, (k + 3)%N) :: r' | _ => (S1, 3%N) :: R end.
Proof. destruct R as [|[[] k] r]; [reflexivity|reflexivity|]. cbn [pushc sym_eqb]. do 2 f_equal; try lia. Qed.
Lemma rle0 d k r : forall cs, rle_cells cs = (S1, k) :: r ->
  rle_cells (repeat S0 d ++ cs) = match d with O => (S1, k) :: r | _ => (S0, N.of_nat d) :: (S1, k) :: r end.
Proof.
  intros cs E. induction d as [|d IH]; [exact E|]. cbn [repeat app rle_cells]. rewrite IH. destruct d as [|d]; [reflexivity|].
  cbn [pushc sym_eqb]. do 2 f_equal; try lia.
Qed.
Lemma goD_eq cs : forall Dg, goD Dg (rle_cells cs) = rle_cells (flat (enc Dg) ++ cs).
Proof.
  induction Dg as [|d D1 IH]; [reflexivity|]. cbn [goD enc]. unfold flat. rewrite flat_map_app. fold (flat (dt d)). fold (flat (enc D1)).
  rewrite <- app_assoc, cells_dt, IH. cbv zeta.
  set (R := rle_cells (flat (enc D1) ++ cs)).
  assert (E : rle_cells (S1 :: S1 :: S1 :: flat (enc D1) ++ cs) = match R with (S1, k) :: r' => (S1, (k + 3)%N) :: r' | _ => (S1, 3%N) :: R end)
    by (cbn [rle_cells]; fold R; apply push111).
  destruct R as [|[[] k] r]; rewrite (rle0 d _ _ _ E); destruct d; reflexivity.
Qed.
Theorem regR_eq Dg T : regR Dg T = rle_cells (S0 :: flat (enc Dg) ++ tc T).
Proof. unfold regR. rewrite goD_eq. reflexivity. Qed.
Definition outY (L0 : list run) (n : N) (Dg : list nat) (T : tailT) (R2 : list run) : rcfg :=
  (C, (S0, 2%N) :: (S1, n) :: L0, S1, regR Dg T ++ R2).
Lemma outY_eq L0 n Dg T R2 : outY L0 n Dg T R2 = lm_out L0 n (enc Dg) T R2.
Proof. unfold outY, lm_out. rewrite regR_eq. reflexivity. Qed.

(* ---------- reading ---------- *)
Definition dm3 (j : N) : N * N :=
  match j with
  | 3%N => (1%N, 0%N) | 6%N => (2%N, 0%N) | 4%N => (1%N, 1%N) | 9%N => (3%N, 0%N) | 5%N => (1%N, 2%N)
  | _ => ((j / 3)%N, (j mod 3)%N)
  end.
Lemma dm3_eq j : dm3 j = ((j / 3)%N, (j mod 3)%N).
Proof. unfold dm3. repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; reflexivity. Qed.
Fixpoint goY (RR : list run) (acc : list nat) {struct RR} : option (list nat * tailT * list run) :=
  match RR with
  | (S0, a) :: R1 =>
    match R1 with
    | (S1, j) :: R2 =>
      if (a <=? dmax)%N then
        let '(q, rm) := dm3 j in
        if (q =? 0)%N then
          if (j =? 2)%N then
            (if (a =? 1)%N then Some (rev_append acc [], t011, R2)
             else if (a =? 2)%N then Some (rev_append acc [], t0011, R2) else None)
          else None
        else if (q <=? qmax)%N then
          let acc' := match q with 1%N => N.to_nat a :: acc | _ => repeat 0%nat (N.to_nat q - 1)%nat ++ N.to_nat a :: acc end in
          if (rm =? 0)%N then goY R2 acc'
          else if (rm =? 1)%N then Some (rev_append acc' [], t1, R2) else Some (rev_append acc' [], t11, R2)
        else None
      else Some (rev_append acc [], tE, RR)
    | _ => Some (rev_append acc [], tE, RR)
    end
  | _ => Some (rev_append acc [], tE, RR)
  end.
Lemma goY_eq : forall RR acc, goY RR acc = parse_go7 RR acc.
Proof.
  fix IH 1. intros [|[[] a] R1] acc; [reflexivity| |reflexivity]. destruct R1 as [|[[] j] R2]; [reflexivity|reflexivity|].
  cbn [goY parse_go7]. destruct (a <=? dmax)%N; [|reflexivity]. rewrite dm3_eq. cbv zeta.
  destruct (j / 3 =? 0)%N; [reflexivity|]. destruct (j / 3 <=? qmax)%N; [|reflexivity].
  replace (match (j / 3)%N with 1%N => N.to_nat a :: acc | _ => repeat 0%nat (N.to_nat (j / 3) - 1)%nat ++ N.to_nat a :: acc end)
    with (repeat 0%nat (N.to_nat (j / 3) - 1)%nat ++ N.to_nat a :: acc) by (destruct (j / 3)%N as [|[p|p|]]; reflexivity).
  rewrite IH. reflexivity.
Qed.
Definition parseRY (RR : list run) : option (list nat * tailT * list run) :=
  match RR with
  | (S0, a) :: R1 => if (1 <=? a)%N then goY ((S0, a - 1)%N :: R1) [] else None
  | _ => None
  end.
Lemma parseRY_eq RR : parseRY RR = parse7R RR.
Proof. destruct RR as [|[[] a] R1]; try reflexivity. unfold parseRY, parse7R. rewrite goY_eq. reflexivity. Qed.
Definition parseY (RR : list run) : option (list nat * tailT) := match parseRY RR with Some (Dg, T, _) => Some (Dg, T) | None => None end.
Lemma parseY_eq RR : parseY RR = parse7 RR.
Proof. unfold parseY. rewrite parseRY_eq, parse7_R. reflexivity. Qed.

(* ---------- division by 3 and the value of a word ---------- *)
Local Open Scope N_scope.
Definition db0 (q : N) : N := match q with N0 => N0 | Npos p => Npos (xO p) end.
Definition db1 (q : N) : N := match q with N0 => 1 | Npos p => Npos (xI p) end.
Fixpoint d3 (p : positive) : N * N :=
  match p with
  | xH => (0, 1)
  | xO p' => let '(q, r) := d3 p' in match r with N0 => (db0 q, 0) | Npos xH => (db0 q, 2) | _ => (db1 q, 1) end
  | xI p' => let '(q, r) := d3 p' in match r with N0 => (db0 q, 1) | Npos xH => (db1 q, 0) | _ => (db1 q, 2) end
  end.
Lemma db0_ok q : db0 q = 2 * q. Proof. destruct q; reflexivity. Qed.
Lemma db1_ok q : db1 q = 2 * q + 1. Proof. destruct q; reflexivity. Qed.
Lemma d3_ok p : let '(q, r) := d3 p in Npos p = 3 * q + r /\ (r = 0 \/ r = 1 \/ r = 2).
Proof.
  induction p as [p IH|p IH|]; [| |cbn; lia]; cbn [d3]; destruct (d3 p) as [q r]; destruct IH as [E [-> |[-> | ->]]]; rewrite ?db0_ok, ?db1_ok; lia.
Qed.
Definition dv3 (n : N) : N := match n with N0 => 0 | Npos p => fst (d3 p) end.
Lemma dv3_eq n : dv3 n = n / 3.
Proof.
  destruct n as [|p]; [reflexivity|]. pose proof (d3_ok p) as H. unfold dv3. destruct (d3 p) as [q r]. destruct H as [E Hr]. cbn [fst].
  apply (N.div_unique _ _ q r); lia.
Qed.
Definition dc0 (v : N) : N := match v with N0 => 0 | Npos p => Npos (xO (xO p)) end.
Definition dc1 (v : N) : N := match v with N0 => 1 | Npos p => Npos (xI (xO p)) end.
Definition dc2 (v : N) : N := match v with N0 => 2 | Npos p => Npos (xO (xI p)) end.
Definition dc3 (v : N) : N := match v with N0 => 3 | Npos p => Npos (xI (xI p)) end.
Lemma dc_ok v : dc0 v = 4 * v /\ dc1 v = 1 + 4 * v /\ dc2 v = 2 + 4 * v /\ dc3 v = 3 + 4 * v.
Proof. destruct v; cbn [dc0 dc1 dc2 dc3]; lia. Qed.
Fixpoint rp0 (n : nat) (v : N) : N := match n with O => v | S n' => rp0 n' (dc0 v) end.
Lemma rep_mid n (acc : list N) : 0 :: repeat 0 n ++ acc = repeat 0 n ++ 0 :: acc.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [repeat app]. rewrite <- IH. reflexivity. Qed.
Lemma rp0_ok n : forall acc, ofdig4 (repeat 0 n ++ acc) = rp0 n (ofdig4 acc).
Proof.
  induction n as [|n IH]; intro acc; [reflexivity|]. cbn [repeat app rp0]. rewrite rep_mid, IH. cbn [ofdig4]. destruct (dc_ok (ofdig4 acc)) as [E _]. rewrite E. reflexivity.
Qed.
Fixpoint xvY (w : list ps) (v c : N) : N * N :=
  match w with
  | [] => (v, c + 1)
  | x :: w' =>
    match x with
    | pD => xvY w' (dc0 v) (c + 3) | pC => xvY w' (dc1 v) (c + 2) | pB => xvY w' (dc2 v) (c + 4) | lin3k_phi.pA => xvY w' (dc3 v) (c + 3)
    | pDp => (rp0 (length w') (dc0 v), c + 1) | pBp => (rp0 (length w') (dc2 v), c + 2)
    end
  end.
Lemma xvY_ok w : forall acc c, xvY w (ofdig4 acc) c = (ofdig4 (fst (xacc w acc c)), snd (xacc w acc c)).
Proof.
  induction w as [|x w IH]; intros acc c; [reflexivity|]. destruct (dc_ok (ofdig4 acc)) as (E0 & E1 & E2 & E3).
  destruct x; cbn [xvY xacc]; rewrite ?E0, ?E1, ?E2, ?E3; try (rewrite <- IH; reflexivity); cbn [fst snd]; rewrite rp0_ok; reflexivity.
Qed.
Definition rhoY (w : list ps) : N := let '(v, c) := xvY w 0 0 in dv3 (dc0 v + c - 1).
Lemma rhoY_eq w : rhoY w = rhoW w.
Proof.
  unfold rhoY, rhoW. change 0 with (ofdig4 []) at 1. rewrite xvY_ok. destruct (xacc w [] 0) as [ds c]. cbn [fst snd].
  destruct (dc_ok (ofdig4 ds)) as [E _]. rewrite dv3_eq, E. reflexivity.
Qed.
Definition decodeY (D : list nat) (T : tailT) : option (fam * N) :=
  match D with
  | 2%nat :: D' =>
    match tail_lo T with
    | None =>
      match rev_append D' [] with
      | O :: RR =>
        let B := rev_append RR [] in
        if Nat.even (length B) then
          match pairs B with Some w => Some (FE (length w) T, rhoY w) | None => None end
        else match B with
             | h :: B' => match pairs B' with
                          | Some w => Some (FO (length w) T, odd_sW h (rhoY w) (length w))
                          | None => None end
             | [] => None end
      | _ => None
      end
    | Some _ => decodeW D T
    end
  | _ => None
  end.
Lemma decodeY_eq D T : decodeY D T = decodeW D T.
Proof.
  unfold decodeY, decodeW. destruct D as [|[|[|[|d]]] D']; try reflexivity. destruct (tail_lo T) as [lo|]; [reflexivity|].
  destruct (rev_append D' []) as [|[|x] RR]; try reflexivity. cbv zeta. destruct (Nat.even _).
  - destruct (pairs _) as [w|]; [rewrite rhoY_eq|]; reflexivity.
  - destruct (rev_append RR []) as [|h B']; [reflexivity|]. destruct (pairs B') as [w|]; [rewrite rhoY_eq|]; reflexivity.
Qed.

(* ---------- the fresh member test ---------- *)
Fixpoint findY (fuel p q : nat) (qN : N) : option nat :=
  match fuel with
  | O => None
  | S f => if Nat.ltb p q then if (3 + (qN - N.of_nat p) <=? LpN p) then Some p else findY f (S p) q qN else None
  end.
Lemma findY_eq fuel : forall p q, findY fuel p q (N.of_nat q) = findp fuel p q.
Proof.
  induction fuel as [|f IH]; intros p q; [exact eq_refl|]. cbn [findY findp].
  destruct (Nat.ltb_spec p q) as [H|H]; [|exact eq_refl].
  replace (3 + (N.of_nat q - N.of_nat p)) with (N.of_nat (3 + (q - p))) by lia. rewrite IH. exact eq_refl.
Qed.
Definition hd6 (Dg : list nat) : bool := match Dg with 2%nat :: O :: 1%nat :: O :: 1%nat :: O :: _ => true | _ => false end.
Definition memY (P : nat) (Dg : list nat) : bool :=
  if hd6 Dg then memOKQ P Dg else
  match findY 64 1 P (N.of_nat P) with
  | Some p => if Nat.leb 2 (P - p) then false else memOKQ P Dg
  | None => memOKQ P Dg
  end.
Lemma memY_eq P Dg : memY P Dg = memOKQ P Dg.
Proof.
  unfold memY. destruct (hd6 Dg) eqn:H6; [reflexivity|]. rewrite findY_eq. unfold memOKQ.
  destruct (findp 64 1 P) as [p|]; [|reflexivity]. destruct (Nat.leb_spec 2 (P - p)) as [H|H]; [|reflexivity].
  symmetry. apply andb_false_iff. right. destruct (list_nat_eqb Dg (freshW P p)) eqn:E; [|reflexivity]. exfalso.
  apply list_nat_eqb_eq in E. subst Dg. revert H6. unfold freshW. destruct (P - p)%nat as [|[|m]]; [lia|lia|]. cbn. discriminate.
Qed.
