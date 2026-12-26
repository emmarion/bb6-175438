From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3c3_marker lin3s7_blk lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e86_obj lin3e86_ogo lin3e88_norm lin3e88_dec.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition pg (g : nat) : option ps := match g with 0 => Some pC | 1 => Some pD | 2 => Some pDp | _ => None end.
Definition pureC (v : bool) (T : tailT) (g : nat) : option ps :=
  if v then match g with 0 => Some pC | _ => None end
  else match T with tE => pg g | t1 => match g with 0 => Some pC | _ => None end | _ => None end.
Definition ckW (W Z : list ps) : nat := Z.to_nat (Ew W - Ew Z).
Lemma mpost_R v T Hd W f j c : hok Hd = true -> inOK v T W -> W <> [] -> (12 * Z.of_nat (length W) <= Ew W)%Z ->
  3 * length W <= f ->
  let k := tnorm (3 * length W) W in let Z := itw k W in
  mpost stop f (rin v Hd W) (tin v T W) j c = Some (rin v Hd Z, tin v T Z, k + j, ckW W Z + c) /\
  decode (rin v Hd Z) (tin v T Z) = Some (Hd, Z) /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length W /\
  (Ew Z = Ew W - Z.of_nat (ckW W Z))%Z /\ ckW W Z <= 4 * k /\ k <= 3 * length W /\
  (forall i, i < k -> ~ okG (itw i W)).
Proof.
  intros HH HI Hne HE Hf k Z. unfold ckW. destruct v; cbn [rin tin inOK] in *.
  - destruct (mpost_V Hd W f j c HH Hne HE Hf) as (ck & A & B & C & D & E & F & G & H & _ & I). fold k in A, B, C, D, E, F, G, H, I. fold Z in A, B, C, D, E, F.
    replace (Z.to_nat (Ew W - Ew Z)) with ck by lia. repeat split; try assumption; lia.
  - destruct (mpost_P Hd T W f j c HH HI Hne HE Hf) as (ck & A & B & C & D & E & F & G & H & _ & I). fold k in A, B, C, D, E, F, G, H, I. fold Z in A, B, C, D, E, F.
    replace (Z.to_nat (Ew W - Ew Z)) with ck by lia. repeat split; try assumption; lia.
Qed.
Lemma mabs_pure v T Hd X g x : pureC v T g = Some x -> inOK v T X ->
  mabs (rin v Hd X) (tin v T X) g = Some (rin v Hd (X ++ [x]), tin v T (X ++ [x]), 0, 0).
Proof.
  intros HP HI. unfold mabs. destruct v; cbn [rin tin inOK pureC] in *.
  - destruct g; [|discriminate]. injection HP as <-. destruct (snoc_ex X HI) as (u & y & ->).
    unfold vtail, regV, vbody. rewrite !removelast_snoc, !last_snoc, dg_snoc.
    destruct y; cbn [plo tailOf idw phi_]; rewrite <- ?app_assoc; cbn [enc]; rewrite ?enc_app; cbn [enc dt repeat app];
      rewrite <- ?app_assoc; cbn [app]; reflexivity.
  - destruct HI as [->| ->]; cbn [pureC] in HP.
    + cbn [idw]. destruct g as [|[|[|g]]]; cbn [pg] in HP; try discriminate; injection HP as <-;
        unfold regP; rewrite dg_snoc, <- !app_assoc, !enc_app; cbn [phi_ plo enc dt dgt repeat app]; rewrite <- !app_assoc; reflexivity.
    + destruct g; [|discriminate]. injection HP as <-. cbn [idw].
      unfold regP; rewrite dg_snoc, <- !app_assoc, !enc_app; cbn [phi_ plo enc dt dgt repeat app]; rewrite <- !app_assoc; reflexivity.
Qed.
Lemma snoc_ne (X : list ps) x : X ++ [x] <> [].
Proof. intro E. apply app_eq_nil in E. destruct E; discriminate. Qed.
Definition pureO (o : eobj) (g : nat) : option (list ps * bool) :=
  match o, pg g with
  | ODd, Some x => Some ([x; pC; pD], true)
  | ODb, Some x => Some ([x; pD], false)
  | _, _ => None
  end.
Lemma snoc3 (X : list ps) a b c : X ++ [a; b; c] = (X ++ [a; b]) ++ [c].
Proof. rewrite <- app_assoc. reflexivity. Qed.
Lemma oid_pure Hd X g o S vo : pureO o g = Some (S, vo) ->
  exists Zr T', oid g o = Some (Zr, T') /\ regP Hd X ++ Zr = rin vo Hd (X ++ S) /\ T' = tin vo t1 (X ++ S) /\ S <> [].
Proof.
  unfold pureO. intro H. destruct o; try discriminate; destruct g as [|[|[|g]]]; cbn [pg] in H; try discriminate;
    injection H as <- <-; cbn [oid rin tin]; eexists; eexists; (split; [reflexivity|]); (split; [|split; [|discriminate]]).
  all: try reflexivity.
  all: try (unfold regP; rewrite dg_app, <- ?app_assoc, ?enc_app; cbn [dg pdig enc dt dgt repeat app]; rewrite <- ?app_assoc; reflexivity).
  all: rewrite snoc3; unfold regP, regV, vbody, vtail;
            rewrite ?removelast_snoc, ?last_snoc; try reflexivity; rewrite dg_app, <- ?app_assoc; cbn [enc]; rewrite ?enc_app;
            cbn [dg pdig phi_ plo tailOf enc dt dgt repeat app]; rewrite <- ?app_assoc; cbn [app]. all: try reflexivity.
Qed.
Lemma cellsW_le w : (cellsW w <= 3 * N.of_nat (length w))%N.
Proof. induction w as [|x v IH]; [cbn; lia|]. cbn [cellsW length]. destruct x; cbn [ccl]; lia. Qed.
