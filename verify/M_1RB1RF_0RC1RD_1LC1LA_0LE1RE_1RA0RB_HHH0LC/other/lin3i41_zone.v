From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e267_class lin3e39_sz lin3e41_tow lin3e551_read lin3e565_seed lin3e570_chain lin3e570_slots lin3e640_stop lin3e722_place lin3e723_intro lin3e725_tag lin3e735_plain lin3e737_ramp lin3h101_row lin3h22_values lin3h42_rect lin3h53_stack lin3i25_sizes lin3i27_grow lin3i27_rect lin3i31_tower lin3i34_ten lin3i36_line lin3i36_visit lin3i37_bridge lin3i41_bridge lin3i41_prices lin3i41_tenf lin3r_rules.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3h22_values.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h42_rect.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation overRow := lin3e570_chain.overRow.
Local Notation rowsT := lin3h53_stack.rowsT.
Local Notation stackOver := lin3h53_stack.stackOver.
Local Notation stackV := lin3i36_visit.stackV.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Notation callV := lin3i36_line.callV.
Local Notation rowsOf := lin3i36_line.rowsOf.
Local Notation tcnt := lin3i37_bridge.tcnt.
Local Notation tieOK := lin3i37_bridge.tieOK.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation risenOver := lin3i41_bridge.risenOver.
Local Notation farTen := lin3i41_bridge.farTen.
Local Notation atTen := lin3e640_stop.atTen.
Local Notation tenFields := lin3i41_tenf.tenFields.
Local Notation irrTenF := lin3i41_tenf.irrTenF.
Local Notation rowP := lin3i25_sizes.rowP.
Local Open Scope nat_scope.
Local Opaque lin3h22_values.amountAt.
Section StartF.
Variables (n:nat) (d2:ldat) (dsc:nat->ldat).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Theorem ten_namedF FbN m kd e1 (c:Q*tape) : irrTenF n d2 dsc FbN m kd e1 c ->
 let h:=13*4^(S m)-3 in
 exists R v z y0 w, farTen n m kd e1 R v /\
  callV n FbN R (thirdDate h) z c /\ overRow d2 amK h z y0 /\
  stackOver (lin3h53_stack.moved (lin3i27_grow.rowsUp n d2 dsc 0 (S m)) 10) y0 w /\
  atTen (dsc (S m)) (lin3i27_grow.baseT n d2 dsc (S m)) 3 v w /\
  lin3e551_read.visible w=tenFields (dsc (S m)) (lin3i27_grow.baseT n d2 dsc (S m)).
Proof.
 intros (sk & pk & tt & rho & v & z & y0 & w & KC & Hr & PB & (R & Suf & Free) & O & St & (AT & VF) & Rd) h.
 fold h in Free,O,Rd. exists R,v,z,y0,w.
 split;[exists sk,pk,tt,rho;exact (conj KC (conj Hr (conj PB Suf)))|].
 split;[|exact (conj O (conj St (conj AT VF)))].
 unfold lin3i36_line.callV. revert Free Rd. generalize (thirdDate h). intros u Free Rd.
 replace (2*u+4) with (2*S u+2) by (clear;lia). exact (conj Free Rd).
Qed.
Theorem ten_startNF FbN m kd e1 (c:Q*tape) (lc lt:rowsT) (qs:list nat) hc P g M :
 irrTenF n d2 dsc FbN m kd e1 c ->
 lin3h53_stack.moved (lin3i27_grow.rowsUp n d2 dsc 0 (S m)) 10=lc++lt ->
 lin3i36_line.aligned ((d2,amK,13*4^(S m)-3)::lc) hc ->
 visitsV P g M (stackV (callV n FbN) ((d2,amK)::rowsOf lc)) ->
 tieOK lt qs P g hc -> hc+tcnt lt qs<=M -> 0<tcnt lt qs ->
 exists R v w t dst, c -[tm]->+ dst /\ stackV (callV n FbN) ((d2,amK)::rowsOf lc) R (hc+tcnt lt qs) t dst /\
  farTen n m kd e1 R v /\ risenOver lt qs t w /\
  atTen (dsc (S m)) (lin3i27_grow.baseT n d2 dsc (S m)) 3 v w /\
  lin3e551_read.visible w=tenFields (dsc (S m)) (lin3i27_grow.baseT n d2 dsc (S m)).
Proof.
 intros H E Al V OK HM Hp.
 destruct (ten_namedF FbN m kd e1 c H) as (R & v & z & y0 & w & Far & Cv & O & St & AT & VF).
 rewrite E in St. destruct (lin3i37_bridge.stack_split lc lt y0 w St) as (y & S1 & S2).
 assert (S0:stackOver ((d2,amK,13*4^(S m)-3)::lc) z y) by (exists y0;exact (conj O S1)).
 pose proof (lin3i36_line.stack_state _ (callV n FbN) R z y c hc Al S0 Cv) as B0.
 destruct (lin3i41_bridge.tie_runN _ lt qs P g M hc R y w c V OK S2 B0 HM Hp) as (t & dst & Run & End & Rs).
 exists R,v,w,t,dst. exact (conj Run (conj End (conj Far (conj Rs (conj AT VF))))).
Qed.
End StartF.
Lemma res_row ka j : 7<=ka -> forall y:Z, ((dlam (dscG ka (S j))*y+dkap (dscG ka (S j))) mod 4=3)%Z.
Proof.
 intros K y. cbn [lin3i31_tower.dscG].
 match goal with |- context[lin3i27_rect.rowT ?a ?b ?c ?d ?e ?f ?g ?h ?i ?k j] =>
   destruct (lin3i27_rect.row_shape a b c d e f g h i k j) as (c0 & h0 & a0 & b0 & w0 & E);rewrite E end.
 unfold lin3e267_class.descriptor. cbn [dlam dkap]. exact (lin3e735_plain.tier_residue ka _ K y).
Qed.
Lemma mod_row ka j : dP (dscG ka j) mod 4=0.
Proof.
 rewrite lin3i34_ten.dsc_size. cbn [lin3i25_sizes.rowP]. generalize (rowP (Pnx (lin3e223_place.upperP ka)) j). intro P.
 unfold Pnx. replace (4*P+8) with ((P+2)*4) by lia. apply Nat.Div0.mod_mul.
Qed.
Definition pairRow (f:ldat) (r:Z) (w:list lev) : Prop :=
 let y:=lin3e570_slots.feeAt f r 7 in
 let g:=lin3e570_slots.savedAt f r 7 (lin3e570_slots.keptAt f r 3) in
 lin3e551_read.visible w=tenFields f r /\
 dP f mod 4=0 /\ lin3e737_ramp.smallFee (dP f) y /\ lin3e722_place.priceA (dP f) y /\
 lin3e723_intro.priceB (dP f) g /\ lin3e39_sz.ChSz (dP f) /\ lin3e723_intro.residueB (dP f) g=3 /\
 lin3h101_row.tokenGap (dP f) (lin3e570_slots.keptAt f r 3) /\
 lin3e725_tag.pricesFit f r 10 5.
Theorem pair_row f W x U K (R:lin3h42_rect.rowRect f W x U K)
 (Hres:forall y:Z, ((dlam f*y+dkap f) mod 4=3)%Z) (HP4:dP f mod 4=0) r0 w :
 x 0=r0 -> 9<=U -> 4<=K -> lin3e551_read.visible w=tenFields f r0 -> pairRow f r0 w.
Proof.
 intros <- HU HK V.
 pose proof (lin3i41_prices.kept_token f W x U K R Hres HP4 3 ltac:(lia) ltac:(change ((3+3)/2) with 3;lia)) as Tk.
 pose proof (lin3i41_prices.guard_pair f W x U K R Hres HP4 _ 7 Tk ltac:(lia) ltac:(lia) ltac:(change (9/2) with 4;exact HK)) as GP.
 cbv zeta in GP. destruct GP as (A & B & C & D & E).
 unfold pairRow. cbv zeta. unfold lin3e570_slots.feeAt,lin3e570_slots.savedAt.
 split;[exact V|]. split;[exact HP4|]. split;[exact A|]. split;[exact B|]. split;[exact C|]. split;[exact D|].
 split;[exact E|]. split;[exact Tk|].
 exact (lin3i41_prices.rect_fit f W x U K R Hres HP4 10 ltac:(lia) ltac:(change (10/2) with 5;lia)).
Qed.
