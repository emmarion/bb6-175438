From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e111_conv lin3e201_apply lin3e203_parent lin3e20_zone lin3e216_room lin3e218_return lin3e218_space lin3e221_loop lin3e223_place lin3e226_space lin3e41_fin lin3e532_budget lin3e570_ready lin3e714_reserve lin3ex6_open lin3ex6u_c_x06_base lin3ex6u_c_x06_open lin3ex6u_c_x06_w_i28_link lin3ex6u_c_x06_w_i31_inst lin3ex6u_c_x06_w_i31_laws lin3ex6u_c_x06_w_i41_tenc lin3f07_parent lin3f77_gap lin3f85_top lin3h12_join lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3i25_band lin3i25_sizes lin3i28_inst lin3i31_tower lin3i41_tenf lin3r_rules lin3v17_lopen lin3x17_row lin3x21_open.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3f07_parent lin3e203_parent lin3e221_loop lin3e218_return lin3e218_space lin3e532_budget.
Import ListNotations.
From L3 Require Import lin3e226_space lin3e201_apply lin3h12_join lin3h30_ladder lin3e20_zone lin3e223_place lin3h17_e546_gate lin3h22_values lin3e216_room lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
From L3 Require Import lin3i25_sizes lin3i25_band lin3i28_inst lin3i31_tower.
Local Open Scope nat_scope.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation creditAt := lin3e532_budget.creditAt.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation childClock := lin3e570_ready.childClock.
Local Open Scope nat_scope.
Local Notation handFacts := lin3v17_lopen.handFacts.
Theorem line_open_ten26 n j Pr (res:nat) (src dst0:Q*tape) :
 let ka:=level n in let e:=exitSize n in let C:=Pnx (lin3e223_place.upperP ka) in
 let M:=ka-6 in let f:=farX e C (ka-4) in
 Nat.even n=false -> 9<=ka<=ka -> lin3ex6u_c_x06_base.openLevel ka -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert ka j -> liftsAt ka -> irrBand n res ->
 handFacts n Pr ->
 src -[tm]->+ dst0 -> lin3f85_top.endStateM n Pr res dst0 ->
 exists (FbN:N) kd hd v len st r X b0 (dst:Q*tape),src -[tm]->+ dst /\ Pr kd hd (S v) len /\
  lin3e714_reserve.margin r X kd hd (S v) b0 st /\
  lin3i41_tenf.irrTenF n (lin3e41_fin.d3K ka j j 0) (dscG ka) FbN M kd (2+v+f) dst.
Proof.
 intros ka e C M f Odd K Op J Cert Lf Band HF Run End.
 pose proof (Nat.pow_nonzero 4 (ka-6) ltac:(lia)) as T.
 destruct (band_first n res ltac:(lia) Band) as (Le & Fit).
 destruct End as (G & gd & len & st & r & X & kd & hd & y0 & b0 & Eg & -> & F & Am & EG & R & HX & Mg & HP).
 pose proof (proj1 (lin3e201_apply.sizes n)) as T20.
 assert (Sz:lin3e203_parent.sizeV (lin3e201_apply.t0 n)<=res).
 { pose proof (proj2 (proj2 (lin3e226_space.exit_scale n))) as D. unfold lin3e218_return.depth in D. lia. }
 destruct (lin3h12_join.ample_room (lin3e201_apply.t0 n) res G T20 Sz Am) as (Need & Room).
 assert (Big:lin3e218_space.ample (exitSize n) G).
 { pose proof (lin3e216_room.compare_p4 _ _ Le). unfold lin3e218_space.ample in *. lia. }
 destruct (lin3ex6u_c_x06_open.open_far26 n _ _ gd G res _ src Odd ltac:(change (S (S n)+2) with ka;unfold lin3ex6u_c_x06_base.openLevel in Op;destruct Op as [Op|[Op1 Op2]];[left;lia|right;split;[lia|exact Op2]]) Eg Need Room Big F Run Le Am)
   as (c & y & b & R1 & Yb & Bb & Ub & Cr & Far).
 assert (E:(Z.of_nat G=Z.of_nat len+lin3f07_parent.endGap st+lin3f77_gap.entryK n)%Z).
 { rewrite <-lin3f77_gap.gap_split. apply lin3f77_gap.tonat_pos;[exact EG|].
   pose proof (lin3e111_conv.p4_pos res) as P. unfold lin3e218_space.ample in Am. clear -Am P. lia. }
 pose proof (lin3f77_gap.endGap_high r X kd hd y0 b0 st R HX Mg) as Hg.
 destruct (lin3ex6u_c_x06_w_i31_laws.carry_law n K) as [jc Ca].
 destruct (lin3ex6u_c_x06_w_i28_link.open_to_grown n jc jc 0 j j 0 (dscG ka) _ (lin3f07_parent.endTail st) y b res _ _ c K Op
   Ca (lin3ex6u_c_x06_w_i31_laws.birth_law n K) (lin3ex6u_c_x06_w_i31_inst.rect_law n j j j 0 K J Cert) ltac:(fold ka;lia) ltac:(fold ka;lia)
   Yb Cr Fit Far) as (g & mid & Run2 & Gr & Gp).
 destruct (HF kd hd y0 len HP) as (Kn & v & -> & K5 & He1 & He2 & Cap).
 pose proof (Cap G b ltac:(clear -E Hg;lia) Ub) as CapB.
 destruct (lin3ex6u_c_x06_w_i41_tenc.ten_closedF n j j 0 j _ res b 0 g mid v r X kd hd b0 st K J Cert Lf (Nat.le_0_l _) Cr Band CapB K5 Mg Kn Gp He1 He2 Gr)
   as (dst & Run3 & Tn).
 eexists. exists kd. exists hd. exists v. exists len. exists st. exists r. exists X. exists b0. exists dst.
 split;[exact (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ R1 Run2) Run3)|].
 split;[exact HP|]. split;[exact Mg|exact Tn].
Qed.
Lemma open_mod ka : lin3ex6_open.openReady ka -> ka mod 4=1 -> lin3ex6u_c_x06_base.openLevel ka.
Proof.
 intros K H. unfold lin3ex6u_c_x06_base.openLevel. destruct (le_gt_dec ka 17) as [L|L];[left;exact L|right]. split;[pose proof (Nat.div_mod_eq ka 4);lia|].
 pose proof (Nat.div_mod_eq ka 4) as E. rewrite H in E.
 destruct (le_gt_dec ka (70+4)) as [L7|L7].
 - assert (A:In ka (seq 20 11++seq 33 6++seq 40 22++seq 63 4++seq 68 10)).
   { rewrite !in_app_iff,!in_seq. assert (D:ka<>31 /\ ka<>32 /\ ka<>39) by lia. lia. }
   exact (proj1 (forallb_forall _ _) lin3x21_open.open_test_all ka A).
 - exact (K ltac:(lia) H).
Qed.
