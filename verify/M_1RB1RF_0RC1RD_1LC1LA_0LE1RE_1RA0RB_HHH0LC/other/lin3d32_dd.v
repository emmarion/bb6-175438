From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d28_climb lin3d28_dd lin3d28_aend lin3d32_rho lin3d32_climb.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope nat_scope.
Definition rt_eq_dec (a b : rt) : {a = b} + {a <> b}.
Proof. decide equality. Defined.
Fixpoint decT (X : list rt) (d : nat) : option (list nat) :=
  match X with
  | [] => if Nat.eqb d 0 then Some [] else None
  | Tp :: X' => decT X' (S d)
  | T1 :: X' => match decT X' 0 with Some Ds => Some (S d :: Ds) | None => None end
  | T0 :: X' => if Nat.eqb d 0 then match decT X' 0 with Some Ds => Some (0 :: Ds) | None => None end else None
  end.
Definition psOf (a b : nat) : option ps :=
  match a, b with
  | 1, 0 => Some pA | 1, 1 => Some pB | 1, 2 => Some pBp
  | 0, 0 => Some pC | 0, 1 => Some pD | 0, 2 => Some pDp
  | _, _ => None
  end.
Fixpoint toPs (Ds : list nat) : option (list ps) :=
  match Ds with
  | [] => Some []
  | a :: b :: Ds' => match psOf a b, toPs Ds' with Some x, Some w => Some (x :: w) | _, _ => None end
  | _ => None
  end.
Definition evenW (Y : list rt) : option (list ps) :=
  match decT Y 0 with Some (2 :: Ds) => toPs (removelast Ds) | _ => None end.
Definition ddChk (Pt : nat) (f : Z) (h : nat) (w : list ps) (k : nat) : option (list ps * Z * nat) :=
  if contactChk Pt f h w then
    match ddcontact (enc (2 :: h :: dg w ++ [0])) with
    | None => None
    | Some Y =>
        match iterC k Y tE with
        | Some (Y', tE, u) =>
            match evenW Y' with
            | Some wb =>
                match rhoT wb with
                | Some (rb, _) =>
                    if list_eq_dec rt_eq_dec Y' (enc (2 :: dg wb ++ [0])) then Some (wb, rb, u) else None
                | None => None
                end
            | None => None
            end
        | _ => None
        end
    end
  else None.
Theorem ddChk_sound Pt (e : Z) h w k wb rb u : ddChk Pt (e + c1 Pt) h w k = Some (wb, rb, u) ->
  DDOK Pt e (length wb) (Z.to_nat rb) k u /\ Z.to_nat rb < Lp (length wb).
Proof.
  unfold ddChk. destruct (contactChk Pt (e + c1 Pt) h w) eqn:HC; [|discriminate].
  destruct (ddcontact (enc (2 :: h :: dg w ++ [0]))) as [Y|] eqn:HY; [|discriminate].
  destruct (iterC k Y tE) as [[[Y' T'] u']|] eqn:HI; [|discriminate].
  destruct T'; try discriminate.
  destruct (evenW Y') as [wb'|]; [|discriminate].
  destruct (rhoT wb') as [[rb' lb']|] eqn:Hr; [|discriminate].
  destruct (list_eq_dec rt_eq_dec Y' (enc (2 :: dg wb' ++ [0]))) as [EY|]; [|discriminate].
  intro E. inversion E; subst wb' rb' u'. clear E.
  destruct (rhoT_spec wb rb lb' Hr) as (Hl & Hrb & Hb).
  split; [|lia].
  intros s Hs HU HR.
  destruct (contact_is_cand Pt e h w s HC Hs HU HR) as (r & l & _ & _ & HX & _).
  exists Y. rewrite HX. split; [exact HY|]. rewrite HI, EY. unfold phiE. rewrite Hb. reflexivity.
Qed.
Definition aendChk (P : nat) (f : Z) (q k : nat) : option (list ps * Z * nat) :=
  match climbChk P f (hcZ q) (0, []) with
  | Some (Pt, ft, (h, w)) => if andb (Z.leb ft 2) (Z.eqb (ft mod 4) 2) then ddChk Pt ft h w k else None
  | None => None
  end.
Theorem aend_chk P (e : Z) q k wb rb u : 1 <= P -> aendChk P (e + c1 P) q k = Some (wb, rb, u) ->
  ClimbOK P e (hc q) /\ (clast P e (hc q) < 0)%Z /\ (clast P e (hc q) mod 4 = 2)%Z /\
  DDOK (length (hc q) + P) (clast P e (hc q)) (length wb) (Z.to_nat rb) k u /\ Z.to_nat rb < Lp (length wb).
Proof.
  intros HP. unfold aendChk.
  destruct (climbChk P (e + c1 P) (hcZ q) (0, [])) as [[[Pt ft] [h w]]|] eqn:HC; [|discriminate].
  destruct (andb (Z.leb ft 2) (Z.eqb (ft mod 4) 2)) eqn:Hf; [|discriminate].
  intro HD.
  destruct (climbChk_hc q P e (0, []) Pt ft (h, w) HP HC Hf) as (HOK & Hneg & Hm & HPt & Hft).
  rewrite Hft in HD. destruct (ddChk_sound Pt (clast P e (hc q)) h w k wb rb u HD) as [HDD Hr].
  rewrite hc_len. subst Pt. auto.
Qed.
