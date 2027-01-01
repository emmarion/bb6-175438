(* The table of single readings: what one word does to a register of any kind, value and residue. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require margin_range register_residue train_left.
From L3 Require Import frozen_word.
Import ListNotations.
Import frozen_word.
Local Open Scope nat_scope.
(* What one word does to a register, for all kinds, words and residues.
   reads : the table;  next : the register reached.  The machine does it: raw_table.read_raw. *)
Export train_left.
Import register_head register_state margin_range register_residue.
(* One reading appends `more` base-four digits, so it multiplies the value by 4^more. A turn first reflects the value in its range and gives one binary digit back. *)
Record row := Row { kind : kd; turn : bool; more : nat; plus : Z }.
Definition reads (k : kd) (w : word) (b : nat) : option row :=
  match k, w, b with
  | KE, Mark, _ => Some (Row KE false 1 4)
  | KE, Wide, _ => Some (Row KE true 2 (-32))
  | KE, _, 3 => None
  | KE, Long, _ => Some (Row KV false 3 80)
  | KE, Short, _ => Some (Row K1 false 2 16)
  | K1, Mark, (0 | 2) => Some (Row K1 false 1 4)
  | K1, Mark, _ => Some (Row K1 false 1 28)
  | K1, Long, (0 | 2) => Some (Row KE true 3 (-96))
  | K1, Short, (0 | 2) => Some (Row KV false 3 152)
  | K1, Wide, 2 => Some (Row K1 true 2 16)
  | KV, Mark, 0 => Some (Row KV false 1 4)
  | KV, Mark, 1 => Some (Row K1 true 0 3)
  | KV, Mark, _ => Some (Row KE false 0 (-8 - 3 * Z.of_nat b))
  | KV, Long, 1 => Some (Row KE false 1 (-28))
  | KV, Long, (2 | 3) => Some (Row KV false 2 (-112 - 48 * Z.of_nat b))
  | KV, Short, (2 | 3) => Some (Row K1 false 1 (-32 - 12 * Z.of_nat b))
  | _, _, _ => None
  end.
(* What a row asks for, at every size of the register. Blanks behind the word: none if its cells are the next digits and the value is not reflected, and six
   otherwise. Value left at the word: nothing in the first case, and at most 24 where digits are repaired. *)
Definition fee k w b : Z := match k, w, b with KE, Wide, _ => 6 | KE, _, _ | _, Mark, 0 => 0 | _, _, _ => 6 end.
Definition least k w b : Z := match k, w, b with KE, _, _ | _, Mark, 0 => Z.of_nat b | K1, Mark, 1 => 0 | K1, Mark, (2 | 3) => 4 | _, _, _ => 24 end.
Lemma asks k w b : b < 4 -> (0 <= fee k w b <= 6 /\ 0 <= least k w b <= 24)%Z.
Proof. intro B. destruct k, w; destruct b as [|[|[|[|?]]]]; cbn [fee least]; lia. Qed.
Definition next (e : row) (s : sst) (g : Z) : sst :=
  let '(_, Hd, q, Iv) := s in
  if turn e then
    let V := ((p4 (more e) * (zl s - Iv) + plus e) / 2)%Z in
    match Hd with
    | [] => (kind e, [if (V <? 0)%Z then 1%nat else 0%nat], (more e + q - 1)%nat, V - g)%Z
    | _ => (kind e, [], (more e + q)%nat, V - g)%Z
    end
  else (kind e, Hd, (more e + q)%nat, p4 (more e) * Iv + plus e - g)%Z.
(* Where a row leads: the head digits and the number of digits of the next register. Its value follows from that of the old one, in the range z. *)
Definition headOf (e : row) (h : nat) := if turn e then flipH h else h.
Definition sizeOf (e : row) (h q : nat) := more e + q - (if turn e then (if Nat.eqb h 1 then 0 else 1) else 0).
Definition valueOf (e : row) (z I g : Z) : Z := ((if turn e then (p4 (more e) * (z - I) + plus e) / 2 else p4 (more e) * I + plus e) - g)%Z.
(* A range is a multiple of eight, so the residue of the next value does not depend on the size. *)
Lemma row_fits e k Hd q I g c : 2 <= q -> hok Hd = true -> (forall w, bokP c (bres (valueOf e (8 * w) I g))) ->
  fits (next e (k, Hd, q, I) g) (kind e, headOf e (length Hd), sizeOf e (length Hd) q, c).
Proof.
  intros Q HH W. pose proof (p4_pred q ltac:(lia)) as P. unfold next, zl, fits, headOf, sizeOf, valueOf in *.
  destruct Hd as [|h [|? ?]]; [specialize (W (p4 (q - 1))); replace (8 * p4 (q - 1))%Z with (2 * p4 q)%Z in W by lia
    |specialize (W (2 * p4 (q - 1))%Z); replace (8 * (2 * p4 (q - 1)))%Z with (4 * p4 q)%Z in W by lia|discriminate HH];
    destruct (turn e); (split; [reflexivity|]; split; [reflexivity|]; split; [cbn [length Nat.eqb]; lia|exact W]).
Qed.
Lemma p4_0 : p4 0 = 1%Z. Proof. reflexivity. Qed.
Lemma p4_1 : p4 1 = 4%Z. Proof. reflexivity. Qed.
Lemma p4_2 : p4 2 = 16%Z. Proof. reflexivity. Qed.
Lemma p4_3 : p4 3 = 64%Z. Proof. reflexivity. Qed.
(* The room of a reading: the register can pay, and the row with 28 stays below the top of the range. *)
Definition Room (e : row) (w : word) (s : sst) (g : Z) : Prop :=
  let '(k, Hd, q, Iv) := s in let b := bres Iv in let V := (Iv + Z.of_nat b + Z.of_nat (length Hd) * p4 (S q))%Z in
  (fee k w b <= g /\ least k w b <= V /\ (turn e = true -> (2 <= q)%nat) /\ (plus e = 28 -> V + 8 <= 4 * (Z.of_nat (length Hd) + 1) * p4 q))%Z.
(* what every row shares: the bound of its constant, the residue it leaves, and the room between the two kinds *)
Definition rk k := if isV k then 0 else 2.
Definition half (e : row) : Z := if turn e then 2%Z else 1%Z.
Definition kp k : Z := if isV k then 256%Z else 32%Z.
Lemma row_fact k w b e : b < 4 -> reads k w b = Some e -> (-256 <= plus e <= 152)%Z /\ more e <= 3 /\
  (if turn e then (-96 <= plus e <= 16)%Z /\ rk k + 2 <= 2 * more e + rk (kind e) /\ (2 * (kp (kind e) + 96) <= p4 (more e) * kp k)%Z /\
     (2 <= more e /\ (plus e mod 8 = 0)%Z \/ more e = 0 /\ b = 1 /\ plus e = 3%Z)
   else rk k + 1 <= 2 * more e + rk (kind e) /\ (kp (kind e) + 96 <= p4 (more e) * kp k)%Z /\ ((p4 (more e) * Z.of_nat b - plus e) mod 4 = 0)%Z).
Proof.
  intros B. destruct k, w; destruct b as [|[|[|[|b]]]]; intro E; (discriminate E || (exfalso; clear - B; lia) || clear B); apply Some_inj in E; subst e;
    cbn [plus more turn kind rk kp isV]; rewrite ?p4_0, ?p4_1, ?p4_2, ?p4_3; repeat split; lia.
Qed.
