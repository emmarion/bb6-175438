(* The train move of the evaluated runs. It works on the width, the value
   and the cell count alone, block by block. *)
From BusyCoq Require Import Individual62.
From Coq Require Import Bool List ZArith Lia.
From L3 Require lin3k_phi lin3b2_sim lin3s7_blk lin3e15_psi lin3c1_entry.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c1_to_s8_bor c4_to_r14_win e9_to_e16_pi r_to_t_count.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s7_blk lin3s7_child lin3s8_bor lin3r14_win
 lin3r20_jumpc lin3e15_psi lin3s10_lm.
From L3 Require Import lin3zh_cross.
Local Open Scope N_scope.
(* Read the letters back from their digits. The caller checks the result. *)
Fixpoint letters (D : list nat) : list ps :=
  match D with
  | a :: b :: D' => match a, b with
    | O, O => pC | O, S O => pD | O, _ => pDp | _, O => pA | _, S O => pB | _, _ => pBp end :: letters D'
  | _ => [] end.
(* The value of a word. The test of its marks also gives its index. *)
Definition wordValue (w : list ps) : option Z :=
  match okGS w with
  | Some (l, s) => Some (3 * Z.of_N (l - s - 1) - Z.of_N (cellsW w) - 2 * Z.of_nat (length w))%Z
  | None => None end.
Lemma wordValue_ok w X : wordValue w = Some X -> okG w /\ Ew w = X.
Proof.
  unfold wordValue. destruct (okGS w) as [[l s]|] eqn:E; [|discriminate].
  destruct (okGS_ok _ _ _ E) as (Ok & F & _ & I). intro H. apply Some_inj in H as <-. split; [exact Ok|].
  pose proof (idx3 w F). replace (l - s - 1) with (idx w) by lia. lia.
Qed.
(* An even number of digits after the first 2 includes a head digit. *)
Definition readReg (D : list nat) : option (option bool * list ps * Z) :=
  match D with
  | 2%nat :: D1 =>
    let '(h, D2) := if Nat.even (length D1) then match D1 with d :: D2 => (Some (Nat.eqb d 0), D2) | [] => (None, []) end else (None, D1) in
    let w := letters D2 in
    if (list_nat_eqb D1 (headH h ++ dg w ++ [0%nat]) && Nat.leb 2 (length w))%bool then
      match wordValue w with Some X => Some (h, w, X) | None => None end
    else None
  | _ => None end.
Lemma readReg_ok D h w X : readReg D = Some (h, w, X) -> enc D = regH h w /\ okG w /\ (2 <= length w)%nat /\ Ew w = X.
Proof.
  unfold readReg. destruct D as [|[|[|[|]]] D]; try discriminate. destruct (if Nat.even _ then _ else _) as [h1 D2]. cbv zeta.
  destruct (_ && _)%bool eqn:E; [|discriminate]. destruct (wordValue _) as [X1|] eqn:V; [|discriminate].
  intro H. injection H as <- <- <-. apply andb_prop in E as [E L].
  apply list_nat_eqb_eq in E. apply Nat.leb_le in L. apply wordValue_ok in V. rewrite E. tauto.
Qed.
(* A register ending in t1 has used four zeros of the next gap; ahead says so. *)
Definition ahead (a : bool) : N := if a then 1 else 0.
Definition trainEnd (a : bool) : tailT := if a then t1 else tE.
(* The test whether T is the value of a word of M letters reads its last twelve digits. *)
Definition inside (M : nat) (T : Z) : bool := (0 <=? T)%Z && fits windowSize (Z.to_N T) (4 * N.of_nat M).
Lemma inside_word M T : inside M T = true -> Z.to_N T mod 4 = 0 -> Z.to_N T < 4 ^ N.of_nat (S M) ->
  let v := lin3z09_word.lowDigits (Z.to_N T) M in NF v /\ okW v /\ length v = M /\ Z.of_N (Tv v) = T.
Proof.
  unfold inside. intros H D B. rewrite lin3z09_word.lowDigits_eq. apply andb_prop in H as [H F]. apply Z.leb_le in H.
  pose proof (NF_lowW (Z.to_N T) M) as N0. pose proof (sD_NF_bnd _ N0) as S0. rewrite lowW_length in S0.
  pose proof (Tv_lowW (Z.to_N T) M) as V. rewrite D, (N.mod_small _ _ B), N.add_0_r in V.
  split; [exact N0|]. split; [|split; [apply lowW_length|lia]].
  apply (fits_ok windowSize _ N0). rewrite V. exact (fits_le _ _ _ _ (proj2 S0) F).
Qed.
(* In front of a block the width, the value X, the cell count and the runs
   on the right are enough. The word is written back behind the last block. *)
Definition state : Type := (nat * Z * N * list run)%type.
Section Mode.
Variable a : bool.
Definition block (s : state) : option state :=
  let '(P, X, c, rr) := s in
  match rr with
  | (S0,G) :: (S1,m) :: (S0,H) :: rr1 =>
    let D := G + 4 * ahead a + 2 in let T := (X - Z.of_N D)%Z in
    if (m =? 6) && (3 <=? G) && (4 * ahead a <=? H) && (Z.to_N T mod 4 =? 0) && inside P T
    then Some (S P, (4 * T)%Z, c + D, pushm S0 (H - 4 * ahead a) rr1) else None
  | _ => None end.
Fixpoint blocks (fuel : nat) (s : state) : state :=
  match fuel with O => s | S f => match block s with Some s' => blocks f s' | None => s end end.
(* The word behind a block. *)
Definition wordOf (s : state) : list ps := let '(P, X, _, _) := s in landed (trainEnd a) (lin3z09_word.lowDigits (Z.to_N (X / 4)) (Nat.pred P)).
Variables (l r : side) (h : option bool) (start : Q * tape).
Definition At (w : list ps) (s : state) : Prop :=
  let '(P, X, c, rr) := s in
  length w = P /\ (2 <= P)%nat /\ (X <= 4 ^ Z.of_nat (S P) + 4)%Z /\ okG w /\ (Ew w + 4 + 4 * Z.of_N (ahead a) = X)%Z /\
  exists n, N.of_nat n + cellsW w + 2 * N.of_nat (length w) = c /\
    start -[tm]->* cfgR l n (regH h w) (tc (trainEnd a) *> den rr r).
Lemma block_ok w s s' : At w s -> block s = Some s' -> At (wordOf s') s'.
Proof.
  destruct s as [[[P X] c] rr]. intros (L & HP & HX & Ok & E0 & n & C & Go). unfold block.
  destruct rr as [|[[] G] [|[[] m] [|[[] H] rr]]]; try discriminate.
  destruct (_ && _)%bool eqn:B; [|discriminate]. intro E. apply Some_inj in E as <-.
  apply andb_prop in B as [B I]. apply andb_prop in B as [B D]. apply andb_prop in B as [B HH]. apply andb_prop in B as [Hm HG].
  apply N.eqb_eq in Hm, D. apply N.leb_le in HG, HH. subst m.
  set (T := (X - Z.of_N (G + 4 * ahead a + 2))%Z) in *.
  assert (P0 : (0 <= T)%Z) by (unfold inside in I; apply andb_prop in I as [I _]; apply Z.leb_le, I).
  destruct (inside_word P T I D) as (Nv & Ov & Lv & Vv).
  { apply N2Z.inj_lt. rewrite Z2N.id by exact P0. rewrite N2Z.inj_pow, nat_N_Z. change (Z.of_N 4) with 4%Z. unfold T. lia. }
  assert (Q : (4 * T / 4 = T)%Z) by (rewrite Z.mul_comm; apply Z.div_mul; lia).
  cbv beta iota delta [At wordOf Nat.pred]. rewrite Q. clear Q. set (v := lin3z09_word.lowDigits _ _) in *.
  assert (Ta : 4 * ahead a = 4 * N.of_nat (tlen (trainEnd a))) by (destruct a; reflexivity).
  destruct (cross_marker (trainEnd a) h h w v G H ltac:(destruct a; [right|left]; reflexivity) (iff_refl _) Ok ltac:(congruence) ltac:(lia) Nv Ov HG ltac:(lia)
    ltac:(rewrite Vv; unfold T; lia)) as (Ok' & L' & E' & d & C' & Go').
  rewrite L in L'. split; [exact L'|]. split; [lia|]. split; [rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; unfold T; lia|].
  split; [exact Ok'|]. split; [lia|]. exists (d + n)%nat. split; [lia|].
  rewrite pushm_den, Ta. exact (evstep_trans _ _ _ _ Go (Go' l n _)).
Qed.
Lemma blocks_ok fuel : forall s, At (wordOf s) s -> At (wordOf (blocks fuel s)) (blocks fuel s).
Proof.
  induction fuel as [|f IH]; intros s A; cbn [blocks]; [exact A|].
  destruct (block s) as [s'|] eqn:E; [exact (IH _ (block_ok _ _ _ A E))|exact A].
Qed.
End Mode.
(* The register crosses every block it can pay for. A block uses up runs,
   so their number bounds the count of blocks. *)
Definition train (v : lmv) : option rcfg :=
  match (match vT v with tE => Some false | t1 => Some true | _ => None end), readReg (vDg v) with
  | Some a, Some (h, w, V) =>
    match block a (length w, (V + 4 + 4 * Z.of_N (ahead a))%Z, vn v + cellsW w + 2 * N.of_nat (length w), vR v) with
    | Some s =>
      let s' := blocks a (length (vR v)) s in let w' := wordOf a s' in let '(P, _, c, rr) := s' in
      Some (lm_out (vL0 v) (c - cellsW w' - 2 * N.of_nat P) (regH h w') (trainEnd a) rr)
    | None => None end
  | _, _ => None end.
Theorem train_sound e : VSound e train.
Proof.
  intros v d. unfold train. destruct (match vT v with tE => _ | _ => _ end) as [a|] eqn:ET; [|discriminate].
  assert (E1 : vT v = trainEnd a) by (destruct (vT v); try discriminate; injection ET as <-; reflexivity). clear ET.
  destruct (readReg (vDg v)) as [[[h w] V]|] eqn:ER; [|discriminate].
  destruct (readReg_ok _ _ _ _ ER) as (ED & Ok & L & <-).
  destruct (block _ _) as [s|] eqn:B; [|discriminate]. intros H l r. set (r1 := edgeTail e r).
  set (start := readV v l r1).
  assert (J : At a (den (vL0 v) l) r1 h start w (length w, (lin3c1_entry.Ew w + 4 + 4 * Z.of_N (ahead a))%Z, vn v + cellsW w + 2 * N.of_nat (length w), vR v)).
  { split; [reflexivity|]. split; [exact L|]. split.
    - pose proof (Tv_bnd w) as U. apply N2Z.inj_le in U. rewrite N2Z.inj_pow, nat_N_Z in U. change (Z.of_N 4) with 4%Z in U.
      rewrite !Ew_marks. destruct a; cbn [ahead]; lia.
    - split; [exact Ok|]. split; [reflexivity|]. exists (N.to_nat (vn v)). split; [lia|].
      unfold start, readV, vX. rewrite ED, E1. apply evstep_refl. }
  apply (block_ok _ _ _ _ _ _ _ _ J), (blocks_ok _ _ _ _ _ (length (vR v))) in B. cbv zeta in H.
  destruct (blocks a _ s) as [[[P X] c] rr]. destruct B as (L' & _ & _ & _ & _ & n & C & S).
  apply Some_inj in H as <-. rewrite lm_out_display. rewrite L' in C.
  replace (N.to_nat _) with n by lia. exact S.
Qed.
