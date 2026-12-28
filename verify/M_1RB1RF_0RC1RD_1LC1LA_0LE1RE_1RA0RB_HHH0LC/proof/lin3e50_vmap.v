From L3 Require Import e50_to_e54_e3end e9_to_e16_pi r_to_t_count.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi.
Import lin3t_round lin3k_phi lin3b1_jump lin3r20_round lin3s7_blk lin3e9_unit lin3e15_psi lin3e50_sweep.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Record vst := VS { vk : nat; vodd : bool; vq : nat; vhd : nat; vE : Z; vK : N }.
Definition kindOf (Fm : fam) : nat :=
  match Fm with FE _ t1 | FO _ t1 => 0 | FE _ tE | FO _ tE => 1 | FVE _ | FVO _ => 2 | _ => 3 end%nat.
Definition blkOf (Fm : fam) (s : N) : nat * list ps :=
  match Fm with
  | FE q _ | FVE q => (0%nat, blkN q s)
  | FO q _ | FVO q => let hb := LpN q <? s in (hdd hb, blkN q (if hb then s - LpN q - 1 else s - 1))
  end.
Definition vof (st : rst) : vst :=
  let '(Fm, s, n) := st in
  VS (kindOf Fm) (isOdd Fm) (levF Fm) (fst (blkOf Fm s)) (Ev (snd (blkOf Fm s))) (n + cellsW (snd (blkOf Fm s))).
Lemma vof_E q T W n : okG W -> length W = q -> vof (FE q T, idx W, n) = VS (kindOf (FE q T)) false q 0 (Ev W) (n + cellsW W).
Proof.
  intros Hok Hl. destruct (okG_blk W Hok) as (_ & _ & B). rewrite Hl in B. cbn [vof blkOf isOdd levF fst snd]. rewrite B. reflexivity.
Qed.
