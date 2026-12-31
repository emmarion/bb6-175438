From L3 Require Import d18_to_d26_hand b2_to_s3_walk e17_to_e54_endl e54_to_e90_res r_to_t_count c1_to_s8_bor lin3c1_entry.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3k_phi lin3e15_psi lin3e82_word.
Import lin3s7_blk lin3t_round lin3k_phi lin3c3_marker lin3e15_psi lin3e17_any lin3e82_word lin3e88_pure lin3e90_endd.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Inductive kd := KE | K1 | KV.
Definition isV (k : kd) : bool := match k with KV => true | _ => false end.
Definition kT (k : kd) : tailT := match k with KE => tE | _ => t1 end.
Definition sst : Type := (kd * list nat * nat * Z)%type.
Definition cfgK (k : kd) (Hd : list nat) (W : list ps) (l : side) (n : nat) (r : side) : Q * tape :=
  cfgR l n (rin (isV k) Hd W) (tc (tin (isV k) (kT k) W) *> r).
Definition cfgS (s : sst) := let '(k, Hd, _, _) := s in cfgK k Hd.
Definition Rep (s : sst) (W : list ps) (G : N) : Prop :=
  let '(k, Hd, q, Iv) := s in W <> [] /\ length W = q /\ hok Hd = true /\ (Eh Hd W = Iv + Z.of_N G)%Z.
Definition p4 (q : nat) : Z := Z.shiftl 1 (2 * Z.of_nat q).
Lemma p4_eq q : p4 q = (4 ^ Z.of_nat q)%Z.
Proof. unfold p4. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.pow_mul_r by lia. change (2 ^ 2)%Z with 4%Z. lia. Qed.
Lemma fourS p : p4 (S p)=(4*p4 p)%Z.
Proof. rewrite !p4_eq,Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.
Lemma four_pos p : (0 < p4 p)%Z.
Proof. rewrite p4_eq. apply Z.pow_pos_nonneg;lia. Qed.
Lemma p4plus p q : p4 (p+q)=(p4 p*p4 q)%Z.
Proof. rewrite !p4_eq, Nat2Z.inj_add,Z.pow_add_r by lia. reflexivity. Qed.
Notation passes := lin3e90_pair.passes.
Definition passesZ (z : Z) : Z := (3 * z + 7)%Z.
Lemma passes_Z q : passesZ (Z.of_nat q) = Z.of_nat (passes q). Proof. unfold passesZ, passes. lia. Qed.
Lemma passes_nn z : (0 <= z -> 0 <= passesZ z)%Z. Proof. unfold passesZ. lia. Qed.
Definition bres (Iv : Z) : nat := Z.to_nat ((- Iv) mod 4).
Definition lval (Hd : list nat) (q : nat) (Iv : Z) : Z := (Iv + Z.of_nat (bres Iv) + hv Hd * p4 (S q))%Z.
Lemma bres_spec Iv : exists d, (- Iv = 4 * d + Z.of_nat (bres Iv))%Z /\ bres Iv < 4.
Proof.
  unfold bres.
  exists ((- Iv) / 4)%Z. split; lia.
Qed.
Lemma Eh4 Hd W : exists a, (Eh Hd W = 4 * a)%Z.
Proof. destruct (lin3c1_entry.Ew_mod4 W) as [a E]. unfold Eh. rewrite p4S, E. exists (a - hv Hd * 4 ^ Z.of_nat (length W))%Z. lia. Qed.
Lemma inOK_k k W : W <> [] -> inOK (isV k) (kT k) W.
Proof. destruct k; cbn [isV kT inOK]; auto. Qed.
Lemma Eh_snoc Hd X x : (Eh Hd (X ++ [x]) = 4 * Eh Hd X + 4 * edg x)%Z.
Proof. unfold Eh. rewrite Ew_app, length_app. cbn [Ew length]. rewrite Nat.add_1_r, !p4S. change (4 ^ Z.of_nat 0)%Z with 1%Z. lia. Qed.
Lemma head_of Z h E : okG Z -> h <= 1 -> Eh [h] Z = E ->
  ((0 <= E)%Z -> h = 0) /\ ((E < -5 * Z.of_nat (length Z))%Z -> h = 1).
Proof.
  intros HZ Hh HE. unfold Eh, hv in HE. pose proof (Ew_ub Z) as HU.
  destruct (okG_blk Z HZ) as (Hf & _ & _). pose proof (idx3 Z Hf) as E3. pose proof (lin3s9_fresh.cellsW_le Z) as HC.
  split; intro H; h01 h; lia.
Qed.
Lemma Some_inj {A} (a b : A) : Some a = Some b -> a = b.
Proof. intro H. injection H as H. exact H. Qed.
Lemma pure_mk k Hd X g x l n r : inOK (isV k) (kT k) X -> pureC (isV k) (kT k) g = Some x ->
  cfgK k Hd X l n ([S0]^^g *> mk6 *> r) = cfgK k Hd (X ++ [x]) l n r.
Proof.
  intros HI HP. destruct (idw_pure (isV k) (kT k) Hd X g x HP HI) as (z & E & H).
  unfold cfgK. rewrite (mark_ident _ _ _ _ _ l n r E), H. reflexivity.
Qed.
Lemma Eh_app2 Hd X x y : (Eh Hd (X ++ [x; y]) = 16 * Eh Hd X + 16 * edg x + 4 * edg y)%Z.
Proof. replace (X ++ [x; y]) with ((X ++ [x]) ++ [y]) by (rewrite <- app_assoc; reflexivity). rewrite !Eh_snoc. lia. Qed.
Lemma Eh_app3 Hd X x y z : (Eh Hd (X ++ [x; y; z]) = 64 * Eh Hd X + 64 * edg x + 16 * edg y + 4 * edg z)%Z.
Proof. replace (X ++ [x; y; z]) with ((X ++ [x; y]) ++ [z]) by (rewrite <- app_assoc; reflexivity). rewrite Eh_snoc, Eh_app2. lia. Qed.
Definition dts_dtsN := lin3e17_val.dts_dtsN.
