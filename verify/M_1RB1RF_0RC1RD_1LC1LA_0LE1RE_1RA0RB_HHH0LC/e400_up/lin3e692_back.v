From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e13_turn lin3e20_zone lin3e213_train lin3e221_loop lin3e223_place lin3e306_contact lin3e306_descend lin3e306_gap lin3e371_end lin3e51_wakef lin3e521_scale lin3e525_bridge lin3e525_relay lin3e539_unwind lin3e540_touch lin3e59_chain lin3e610_shift lin3e628_space lin3e691_drive lin3e691_law lin3e692_band lin3e692_train lin3e93_sweep lin3r_round lin3r_rules.
From Coq Require Import List ZArith NArith Arith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e306_contact lin3e306_descend lin3e306_gap lin3e371_end lin3e521_scale lin3e525_relay lin3e539_unwind lin3e540_touch lin3e525_bridge lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e203_ret.power p4 lin3e539_limit.reward.
From L3 Require Import lin3e213_train lin3e691_drive lin3e691_law lin3e692_band lin3e692_train lin3e628_space lin3e610_shift lin3e59_chain lin3e51_wakef lin3e13_turn lin3e93_sweep.
Local Open Scope nat_scope.
Definition paidMarker n Fb Q p e u f dst :=
 let k:=level n in
 exists ds ss C x v y R,
 let h:=lin3e306_descend.left_gap C v in
 let J:=(endValue (PEof C) p (lin3e306_gap.deficit C x h)-Z.of_nat f)%Z in
 let M:=contact_mass C x h+trainMass p+(10+f) in
 spacing C p /\ dbHeight C p=e /\ contact_info C x v /\
 driveBand e J /\ bres J=f mod 4 /\
 (Z.of_nat y=trainPayment e u J M /\ p4 (S (u+e))<=Z.of_nat y)%Z /\
 fzB (S (u+e)) 0inf=den R 0inf /\
 freeAt n Fb R (S Q) (refill ds ss (atDate k Q) (y+2)) dst.
Theorem resume_marker n Fb Q p e u f c :
 roomAt n Q -> wide_scales4 e u -> (Z.of_nat f<=p4 (e-1))%Z ->
 atDrive n Fb Q p e false u f c ->
 exists dst,c -[tm]->+ dst /\ paidMarker n Fb Q p e u f dst.
Proof.
 intros Room Scale G (ds & ss & Bs & C & x & v & Sp & E & D & K & H & Stop).
 subst e. set (h:=lin3e306_descend.left_gap C v) in *.
 pose proof Sp as (P & U).
 pose proof (drive_band (PEof C) p (lin3e306_gap.deficit C x h) f P U
    (proj1 (proj1 D)) (proj1 H) G) as B.
 destruct (marker_finish _ _ _ _ _ _ Scale B Stop) as (y & Run & Price).
 destruct K as (s & m & Data & Ge & Gap).
 destruct (lin3e59_chain.Fin_fzB (S (u+dbHeight C p)) 0inf (ex_intro _ (@nil run) eq_refl)) as (R & F).
 specialize (Gap (y+2) R (upperP (level n))). rewrite <-F in Gap.
 replace (y+2-2) with y in Gap by lia. rewrite <- (lin3e13_turn.rs_tl0_rep y _) in Gap.
 destruct (shift_room_word n Fb Q s m Bs (repeat Tp (S y)) (fzB (S (u+dbHeight C p)) 0inf) R _
    Room Data Ge eq_refl Gap) as (dst & Step & End).
 exists dst. split;[exact (progress_trans _ _ _ _ Run Step)|].
 exists ds,ss,C,x,v. exists y,R. exact (conj Sp (conj eq_refl (conj D (conj B
    (conj (drive_digit C x v p f) (conj Price (conj F End))))))).
Qed.
