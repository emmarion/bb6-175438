From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e17_val lin3e51_wakef lin3e51_vbf lin3e51_sweepv lin3e93_sweep lin3e107_frzv.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition mvnZ (n0 q : Z) : Z := (2 * (n0 + 1) * (2 * (n0 + 1) * (2 * n0 * q + 4 * (n0 + 1)) + 4 * (n0 + 2) + 1))%Z.
Lemma mvn_Z n0 q : mvnZ (Z.of_nat n0) (Z.of_nat q) = Z.of_nat (mvn n0 q). Proof. unfold mvnZ, mvn. lia. Qed.
Definition kOf (s : sst) : kd := let '(k, _, _, _) := s in k.
Definition pX (s : sst) (p : nat) : nat := if isV (kOf s) then p - 1 else p.
Definition bnX (s : sst) (p : nat) : N := if isV (kOf s) then bneedV p else bneed p.
Definition vfrzX (s : sst) (p : nat) (g2 : N) : option sst :=
  let '(k, Hd, q, Iv) := s in
  let L := lval Hd q Iv in let qz := Z.of_nat q in
  match k with
  | KE => vfrz (k, Hd, q, Iv) p g2
  | K1 => let room := Z.of_N (6 * LpN p) in
          if (bchk p g2 && Nat.eqb (bres Iv) 3)%bool then
            match Hd with
            | [hd] => if ((Z.of_nat hd <=? 1) && (8 <=? L) && (2 * L + 4 * (mfZ qz + 1) + 12 * qz + 40 <=? 8 * p4 q * (Z.of_nat hd + 1))
                          && (4 * (mfZ qz + 1) + 12 * qz + 18 <=? room))%Z
                      then Some (K1, [], S q, -2 * Iv - 34 + 8 * p4 q - (room - 6))%Z else None
            | _ => let F := (-2 * Iv - 34 + 4 * p4 q)%Z in let cb := (4 * (mfZ qz + 1) + 32 * qz + 8)%Z in
                   if ((1 <=? qz) && (8 <=? L) && (2 * L + 4 * (mfZ qz + 1) + 32 * qz + 36 <=? 8 * p4 q) && (cb + 6 <=? room))%Z
                   then (if (0 <=? F - cb)%Z then Some (K1, [0%nat], q, F - (room - 6))%Z
                         else if (F <? -5 * qz)%Z then Some (K1, [1%nat], q, F - (room - 6))%Z else None)
                   else None
            end
          else None
  | KV => let room := Z.of_N (6 * LpN (p - 1)) in
          if (bchkV p g2 && Nat.eqb (bres Iv) 1)%bool then
            match Hd with
            | [hd] => let m := mvnZ (2 * qz) qz in
                      if ((Z.of_nat hd <=? 1) && (1 <=? qz) && (12 <=? L) && (L + 8 * (m + 1) + 24 * qz <=? 4 * p4 q * (Z.of_nat hd + 1))
                          && (4 * (m + 1) + 12 * qz + 3 <=? room))%Z
                      then Some (KE, [], q, (- Iv - 1 + 4 * p4 q) / 2 - (room - 3))%Z else None
            | _ => let m := mvnZ (2 * qz - 1) qz in let F := ((- Iv - 1 + 2 * p4 q) / 2)%Z in let cb := (4 * (m + 1) + 32 * qz)%Z in
                   if ((2 <=? qz) && (12 <=? L) && (L + 8 * (m + 1) + 64 * qz <=? 4 * p4 q) && (cb + 3 <=? room))%Z
                   then (if (0 <=? F - cb)%Z then Some (KE, [0%nat], (q - 1)%nat, F - (room - 3))%Z
                         else if (F <? -5 * (qz - 1))%Z then Some (KE, [1%nat], (q - 1)%nat, F - (room - 3))%Z else None)
                   else None
            end
          else None
  end.
Definition vobjX (s : sst) (o : sobj) : option sst :=
  match o with
  | OB p g2 => match vfrzX s p g2 with
               | Some s1 => match vtrain s1 (dtsN (pX s p)) with Some s2 => vend s2 false (g2 - bnX s p) | None => None end
               | None => None
               end
  | _ => vobj s o
  end.
Fixpoint vsweepX (s : sst) (os : list sobj) : option sst :=
  match os with [] => Some s | o :: t => match vobjX s o with Some s1 => vsweepX s1 t | None => None end end.
