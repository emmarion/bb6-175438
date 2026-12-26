From BusyCoq Require Import Individual62.
From L3 Require Import lin3b2_rle lin3b2_sim lin3s11_frame lin3s12_sim lin3s14_ltape lin3s14_lmove lin3s14_fb lin3s14_sim lin3s14_rfdesc lin3s14_rsim lin3s15_lift.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition lmacs16 : list (nat * lsmac) :=
  [ (301, walkS); (330, fdescLR); (331, childLR); (332, m9LR); (302, m9L); (333, locB); (303, locL); (334, fbLR);
    (308, m9fbL) ].
Lemma lmacs16_sound : Forall (fun p => LSound (snd p)) lmacs16.
Proof.
  repeat constructor; cbn [snd].
  - exact walkS_sound.
  - exact fdescLR_sound.
  - exact childLR_sound.
  - exact m9LR_sound.
  - exact m9L_sound.
  - exact locB_sound.
  - exact locL_sound.
  - exact fbLR_sound.
  - exact m9fbL_sound.
Qed.
Definition isBigCH (c : rcfg) : bool := match mklmvS c with Some v => bigCH v | None => false end.
Definition moveL16 (lim : N) (x : lscfg) : option (nat * (lscfg * N)) :=
  let '((c, Z), ZL) := x in
  if isBigCH c then
    match childLR x with Some r => Some (335, r) | None => moveL15 lim x end
  else
    match ZL with
    | [] | LRuns _ :: _ | LTok _ O :: _ => moveL15 lim x
    | _ => match firstLS lmacs16 x with Some r => Some r | None => moveL15 lim x end
    end.
Theorem moveL16_sound lim x j y k : moveL16 lim x = Some (j, (y, k)) -> LB (sdenL x) (sdenL y) k.
Proof.
  destruct x as [[c Z] ZL]. unfold moveL16.
  destruct (isBigCH c).
  - destruct (childLR _) as [[y1 k1]|] eqn:E; [|apply moveL15_sound].
    intro H. injection H as _ <- <-. exact (childLR_sound _ _ _ E).
  - destruct ZL as [|[Lx|a [|m]] ZL1]; try apply moveL15_sound.
    destruct (firstLS lmacs16 _) as [[j1 [y1 k1]]|] eqn:E; [|apply moveL15_sound].
    intro H. injection H as <- <- <-. exact (firstLS_sound _ lmacs16_sound _ _ _ _ E).
Qed.
