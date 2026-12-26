From L3 Require lin3e257_budget lin3e257_counts lin3e257_free lin3e257_full lin3e257_gate lin3e257_link lin3e258_forecast lin3e258_scale lin3e263_rule lin3e263_scheme lin3e263_tick lin3e273_local lin3e27_cert lin3e27_geo lin3e280_gap lin3e281_clear lin3e282_row lin3e34_tr lin3e38_up lin3e39_link lin3e41_tow lin3e9_inv.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e34_tr lin3e39_link lin3e257_gate lin3e257_budget lin3e257_link lin3e257_full lin3e258_forecast lin3e257_free.
Import ListNotations.
From L3 Require Import lin3e258_scale lin3e257_counts lin3e263_scheme lin3e263_rule lin3e263_tick lin3e273_local lin3e282_row lin3e280_gap lin3e281_clear lin3e27_cert.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma scaled_first d s r post :
 LvD d -> fixedClass d -> InvLd d s -> Firstd d r (rsOf s) ->
 begins post r -> Firstd d (scaleR d r) (rsOf post).
Proof.
 intros D C H F Head. pose proof (input_nonneg d s r D H F) as N.
 change (0<=vL (dlam d) (dkap d) r) in N.
 destruct F as (A & B & X). pose proof (proj1 (proj2 D)) as L.
 split;[exact (res_affL _ _ _ _ _ (mZ_pos _) A C)|].
 split;[unfold scaleR,scG;unfold vL in N;lia|].
 unfold begins in Head. destruct (rsOf post).
 - unfold scaleR. rewrite vL_scG. nia.
 - rewrite Head. reflexivity.
Qed.
Local Open Scope nat_scope.
Local Opaque payable forecast outR lin3e257_div.token lin3e9_unit.KR lin3e230_cost.thirdGap.
Theorem single_row d e s r u mode Q :
 LvD d -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated mode Q (brief s) ->
 payable d r (brief s) ->
 (fullAt Q=true -> forecast d r (brief s)=u) /\
 exists post, InvLd d post /\ Firstd d (scaleR d r) (rsOf post) /\
   betweenD d e post (if fullAt Q then scaleR e u else u) /\
   brief post=localNext d r (brief s).
Proof.
 intros D K J T F B A P.
 assert (Init:initialD d e s ([],0%N,None,None) u) by exact (conj B I).
 destruct (fullAt Q) eqn:C.
 - destruct (full_form _ _ _ A C) as (rs & G & g & gf & ->).
   split;[intro;exact (paid_forecast _ _ _ _ _ _ _ _ _ D J T F Init P)|].
   destruct (paid_room _ _ _ _ _ _ D T F P) as (R & E & Funds & _ & Cap).
   set (st:=(rs,G,Some g,Some gf):lst) in *.
   destruct (row_link d r st (coin d r st) D T F R Cap) as (T1 & Hd).
   pose proof (proj2 (routed d e rs G g gf _ r _ D J Init F R
      (proj1 (proj2 (proj2 Funds))))) as Link. rewrite E in Link.
   exists (empty_row d r st (coin d r st)). split;[exact T1|].
   split;[exact (scaled_first _ _ _ _ D K T F Hd)|].
   split;[exact (Link T1)|]. exact (reset_fields d r rs G g gf _ eq_refl).
 - split;[discriminate|].
   destruct (free_step d mode Q s r D T F A C (paid_free _ _ _ _ _ A C P))
     as (H & R & _).
   destruct (class_next d s r D K T F H R) as (L & X).
   exists (slot d r s). split;[exact L|]. split;[exact X|].
   split;[exact (proj1 (slot_initial _ _ _ _ _ _ Init F R H))|].
   exact (slot_next _ _ _ D T F H).
Qed.
